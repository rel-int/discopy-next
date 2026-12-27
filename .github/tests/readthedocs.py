"""Only a new, failed build of latest wakes the docs thread."""

import io
import json
from datetime import datetime, timezone
from unittest.mock import Mock


def test_failures(readthedocs, monkeypatch):
    now = datetime.now(timezone.utc).isoformat()

    def build(number, state="finished", version="latest", success=False):
        return dict(id=number, created=now, state=dict(code=state),
                    version=version, success=success, commit="a" * 40,
                    _links=dict(notifications="https://example.org"))

    def page(*builds, url=None):
        return io.StringIO(json.dumps(dict(results=builds, next=url)))

    pages = [page(build(8, "cancelled"), build(7, "building"),
                  build(6, version="stable"), build(5, success=True),
                  build(4), url="next"),
             page(build(4), build(3), build(2),
                  dict(build(1), created="2000-01-01T00:00:00Z"))]
    monkeypatch.setattr(readthedocs, "urlopen", Mock(side_effect=pages))
    gh = Mock()
    gh.check_output.side_effect = [now, readthedocs.BUILDS + "2/"]
    monkeypatch.setattr(readthedocs, "subprocess", gh)
    readthedocs.main()
    messages = [call.args[0][-1] for call in gh.run.call_args_list]
    assert len(messages) == 2
    assert readthedocs.BUILDS + "3/" in messages[0]
    assert readthedocs.BUILDS + "4/" in messages[1]
