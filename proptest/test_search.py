"""Contracts of the CI plan, independent of the current matrix size."""

import json
from io import BytesIO
from types import SimpleNamespace
from zipfile import ZipFile

import pytest
from hypothesis import given, seed, settings, strategies as st
from hypothesis.errors import DidNotReproduce

from proptest.conftest import Search, blobs, replay, replay_targets
from proptest.history import completed, main, read, trusted
from proptest.report import DEFERRED, PASSED, SKIPPED, UNSETTLED, XFAILED
from proptest.search import coverage, history_of, plan, stream


MATRIX = {f"test[C{i}.law{j}]": DEFERRED for i in range(30) for j in range(20)}
A, B, C = list(MATRIX)[:3]


def test_replay_after_law_renames():
    braid = "test[balanced.Diagram.braiding]"
    white = "test[peirce.beta.Assertion.looping]"
    old = {"test[balanced.Diagram.braid_then_inverse]": ["left"],
           "test[balanced.Diagram.inverse_then_braid]": ["right"],
           "test[peirce.beta.Diagram.sliding]": [], braid: ["new"]}
    assert replay_targets({braid, white}, old) == {
        braid: ["left", "new", "right"], white: []}


def test_replay_interchanging():
    step = "test[monoidal.Diagram.interchanging]"
    swap = "test[symmetric.Diagram.swapping]"
    old = {"test[monoidal.Diagram.bifunctoriality]": ["first"],
           "test[monoidal.Diagram.pulling]": ["second"],
           "test[symmetric.Diagram.swap_inverse]": []}
    assert replay_targets({step, swap}, old) == {
        step: ["first", "second"], swap: []}


def test_broad_change_has_a_budget_and_stable_streams():
    first = plan("pr:1", MATRIX, set(MATRIX), {}, 300, 1)
    reverse = dict(reversed(MATRIX.items()))
    again = plan("pr:1", reverse, set(MATRIX), {}, 300, 1)
    assert first == again
    assert 0 < len(first["seeds"]) <= first["budget"] < len(MATRIX)
    assert first["estimated"] <= first["budget"]
    assert len(set(first["seeds"].values())) == len(first["seeds"])
    node = next(iter(first["seeds"]))
    assert first["seeds"][node] == stream("pr:1", node) != stream("pr:2", node)
    slower = plan("pr:1", MATRIX, set(), {"costs": dict.fromkeys(MATRIX, 5)},
                  300, 1)
    assert len(slower["seeds"]) < len(first["seeds"])


def test_mandatory_even_over_budget():
    inventory = MATRIX | {"corpus": None, B: XFAILED, C: SKIPPED}
    history = {"failures": {A: ["example"]}, "costs": {A: 1000}}
    frozen = plan("pr:1", inventory, set(), history, 300, 1)
    assert set(frozen["seeds"]) == {"corpus", A, B}
    with pytest.raises(ValueError, match="Cannot replay"):
        plan("pr:1", inventory | {A: SKIPPED}, set(), history, 300, 1)


def test_expensive_cell_stays_in_the_draw():
    history = {"costs": {A: 400}}
    frozen = plan("pr:1", {A: DEFERRED}, set(), history, 300, 1)
    assert frozen["examples"][A] == 2
    assert frozen["estimated"] == 40


def test_rolling_coverage_and_failed_runs():
    green = dict(inventory=MATRIX, outcomes={A: PASSED, B: PASSED},
                 costs={A: 1}, failures={})
    red = dict(inventory={}, outcomes={C: PASSED}, costs={A: 2},
               failures={C: ["example"]})
    history = history_of([(True, green), (False, red)])
    assert history["costs"] == {A: 1}
    assert history["failures"] == red["failures"]
    inventory = MATRIX | {B: SKIPPED}
    del inventory[A]
    frozen = plan("push:sha", inventory, set(), history, 300, 1)
    assert frozen["removed"] == [A] and frozen["stopped"] == [B]
    assert coverage(frozen, {C: UNSETTLED})["rolling"] == 0
    assert coverage(frozen, {C: PASSED})["rolling"] == 1
    assert coverage(frozen, {})["deferred"] == 598 - len(frozen["seeds"])


def test_shrunk_blob_replays_without_search():
    values = []

    def check(data):
        values.append(data.draw(st.integers(0, 100)))
        assert values[-1] < 3

    with pytest.raises(AssertionError) as error:
        seed(42)(settings(print_blob=True, max_examples=100)(
            given(data=st.data())(check)))()
    saved, = blobs(error.value)
    values.clear()
    with pytest.raises(AssertionError):
        replay(check, saved)
    assert values == [3]
    replay(lambda data: data.draw(st.integers(0, 100)), saved)

    def undecodable(data):
        data.draw(st.tuples(st.integers(), st.integers()))

    with pytest.raises(DidNotReproduce):
        replay(undecodable, saved)
    replay(undecodable, saved, broken=True)
    with pytest.raises(AssertionError):
        replay(check, saved, broken=True)


def test_lost_worker_does_not_pay_debt(tmp_path, monkeypatch):
    monkeypatch.setattr("proptest.conftest.CELLS", {})
    path = tmp_path / "plan.json"
    frozen = plan("push:sha", {A: DEFERRED, "corpus": None}, set(), {}, 300, 1)
    path.write_text(json.dumps(frozen))
    run = Search(path)
    run.pytest_runtest_logreport(SimpleNamespace(
        nodeid=A, when="call", outcome=PASSED, duration=.1,
        user_properties=[]))
    session = SimpleNamespace(config=SimpleNamespace(), exitstatus=0)
    run.pytest_sessionfinish(session)
    assert session.exitstatus != 0
    assert run.outcomes == {A: UNSETTLED, "corpus": UNSETTLED}


def test_only_main_push_and_schedule_feed_shared_history():
    run = dict(event="push", conclusion="success", head_branch="main",
               head_repository={"full_name": "a/b"})
    assert trusted(run, "a/b") and trusted(run | {"event": "schedule"}, "a/b")
    assert not trusted(run, "fork/b")
    for event in ("pull_request", "workflow_dispatch"):
        assert not trusted(run | {"event": event}, "a/b")


def test_green_retry_keeps_failures_but_not_costs(monkeypatch):
    def api(path):
        if path.startswith("runs/"):
            return json.dumps({"artifacts": [
                dict(id=i, name=f"search-result-{i}") for i in (2, 1)]})
        attempt = int(path.split("/")[1])
        result = dict(inventory=MATRIX, costs={A: attempt}, outcomes={},
                      failures={A: ["example"]} if attempt == 1 else {})
        archive = BytesIO()
        with ZipFile(archive, "w") as file:
            file.writestr("result.json", json.dumps(result))
        return archive.getvalue()

    monkeypatch.setattr("proptest.history.api", api)
    run = dict(id=42, run_attempt=2, conclusion="success")
    history = history_of(read(run))
    assert history["costs"] == {A: 2}
    assert history["failures"] == {A: ["example"]}


def test_missing_legacy_report(tmp_path, monkeypatch):
    run = dict(id=42, run_attempt=1, conclusion="success", event="push",
               head_branch="main", head_repository={"full_name": "a/b"})
    monkeypatch.chdir(tmp_path)
    monkeypatch.setenv("GITHUB_REPOSITORY", "a/b")
    monkeypatch.setenv("GITHUB_EVENT_NAME", "push")
    monkeypatch.setattr("proptest.history.completed", lambda branch: [run])
    monkeypatch.setattr("proptest.history.api",
                        lambda path: '{"artifacts":[]}')
    main()
    history = json.loads((tmp_path / "history.json").read_text())
    assert history == history_of([])


def test_trusted_run_on_second_page(monkeypatch):
    green = dict(event="push", conclusion="success", head_branch="main",
                 head_repository={"full_name": "a/b"})

    def api(path):
        runs = [green] if "&page=2" in path else [{"event": "other"}] * 100
        return json.dumps({"workflow_runs": runs})

    monkeypatch.setattr("proptest.history.api", api)
    assert next(r for r in completed("main") if trusted(r, "a/b")) == green


def test_fork_history_matches_head_and_plan(tmp_path, monkeypatch):
    monkeypatch.chdir(tmp_path)
    monkeypatch.setenv("GITHUB_REPOSITORY", "a/b")
    monkeypatch.setenv("GITHUB_EVENT_NAME", "pull_request")
    monkeypatch.setenv("GITHUB_HEAD_REF", "fix")
    monkeypatch.setenv("SEARCH_HEAD_REPO", "fork/b")
    monkeypatch.setenv("SEARCH_ROOT", "pull_request:42")
    runs = [dict(id=i, run_attempt=1, event="pull_request", pull_requests=[],
                 conclusion="failure", head_branch="fix",
                 head_repository={"full_name": repo})
            for i, repo in enumerate(["other/b", "fork/b", "fork/b"], 1)]

    def download(i, filename):
        if filename == "plan.json":
            return {"root": "pull_request:43" if i == 2 else "pull_request:42"}
        return {"failures": {A: [str(i)]}}

    monkeypatch.setattr("proptest.history.completed", lambda branch: runs)
    monkeypatch.setattr("proptest.history.artifacts", lambda r: {
        "search-plan": r["id"], "search-result-1": r["id"]})
    monkeypatch.setattr("proptest.history.download", download)
    main()
    history = json.loads((tmp_path / "history.json").read_text())
    assert history == history_of([]) | {"failures": {A: ["3"]}}
