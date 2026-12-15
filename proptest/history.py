"""Read shared main history and, separately, a PR's own failures."""

import json
import os
import subprocess
from concurrent.futures import ThreadPoolExecutor
from io import BytesIO
from pathlib import Path
from urllib.parse import urlencode
from zipfile import ZipFile

from proptest.search import history_of


def trusted(run, repository):
    return (run["event"] in ("push", "schedule")
            and run["head_branch"] == "main"
            and run["head_repository"]["full_name"] == repository
            and run["conclusion"] in ("success", "failure"))


def api(path):
    repo = os.environ["GITHUB_REPOSITORY"]
    return subprocess.check_output([
        "gh", "api", f"repos/{repo}/actions/{path}"])


def artifacts(run):
    entries = json.loads(api(
        f"runs/{run['id']}/artifacts?per_page=100"))["artifacts"]
    return {a["name"]: a["id"] for a in entries if not a.get("expired")}


def download(identifier, filename):
    archive = api(f"artifacts/{identifier}/zip")
    with ZipFile(BytesIO(archive)) as file:
        return json.loads(file.read(filename))


def read(run):
    available = artifacts(run)
    latest = f"search-result-{run['run_attempt']}"
    attempts = []
    for name, identifier in available.items():
        if name.startswith("search-result-"):
            result = download(identifier, "result.json")
            green = name == latest and run["conclusion"] == "success"
            attempts.append((green, result))
    if latest not in available and "proptest-report" not in available:
        print(f"::warning::Run {run['id']} has no search result")
    return attempts


def completed(branch):
    query = urlencode(dict(branch=branch, status="completed", per_page=100))
    runs = api(f"workflows/proptest.yml/runs?{query}")
    return json.loads(runs)["workflow_runs"]


def main():
    repo = os.environ["GITHUB_REPOSITORY"]
    recent = [r for r in completed("main") if trusted(r, repo)][:12]
    with ThreadPoolExecutor(4) as pool:
        results = [attempt for runs in pool.map(read, reversed(recent))
                   for attempt in runs]
    if os.environ["GITHUB_EVENT_NAME"] == "pull_request":
        number = int(os.environ["SEARCH_ROOT"].split(":")[1])
        for run in completed(os.environ["GITHUB_HEAD_REF"]):
            retried = run["run_attempt"] > 1
            if (run["event"] == "pull_request"
                    and (run["conclusion"] == "failure" or retried)
                    and number in {p["number"] for p in run["pull_requests"]}
                    and (prior := read(run))):
                results.extend((False, result) for _, result in prior)
                break
    history = history_of(results)
    if not history["inventory"]:
        print("::warning::No green search baseline, using cold costs")
        for run in recent:
            if run["conclusion"] != "success":
                continue
            if legacy := artifacts(run).get("proptest-report"):
                history["legacy"] = download(legacy, "proptest-report.json")
                break
    Path("history.json").write_text(json.dumps(history, sort_keys=True))


if __name__ == "__main__":
    main()
