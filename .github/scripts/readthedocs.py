"""Post one comment per failed build of main, even on a repeated SHA."""

import json
import subprocess
from datetime import datetime, timedelta, timezone
from urllib.request import urlopen

ISSUE = "repos/rel-int/discopy-next/issues/1656"
BUILDS = "https://app.readthedocs.org/projects/discopy-next/builds/"
API = "https://app.readthedocs.org/api/v3/projects/discopy-next/builds/"


def failures(since):
    url = API + "?version__slug=latest&limit=100"
    while url:
        with urlopen(url, timeout=30) as response:
            page = json.load(response)
        for build in page["results"]:
            if datetime.fromisoformat(build["created"]) < since:
                return
            if (build["version"] == "latest"
                    and build["state"]["code"] == "finished"
                    and build["success"] is False):
                yield build
        url = page["next"]


def main():
    # Overlap polls to cover delayed schedules and transient API failures.
    since = datetime.now(timezone.utc) - timedelta(days=1)
    created = subprocess.check_output(
        ["gh", "api", ISSUE, "--jq", ".created_at"], text=True).strip()
    builds = {b["id"]: b for b in failures(
        max(since, datetime.fromisoformat(created)))}
    if not builds:
        return
    comments = ISSUE + "/comments"
    posted = subprocess.check_output([
        "gh", "api", "--paginate", comments + "?per_page=100", "--jq",
        '.[] | select(.user.login == "github-actions[bot]") | .body'],
        text=True)
    for build in reversed(builds.values()):
        link = f"{BUILDS}{build['id']}/"
        if link in posted:
            continue
        message = (f"Read the Docs failed on `main` at {build['commit']}: "
                   f"[build {build['id']}]({link}) "
                   f"([diagnostics]({build['_links']['notifications']})).")
        subprocess.run(["gh", "api", comments, "--silent", "-f",
                        "body=" + message], check=True)


if __name__ == "__main__":
    main()
