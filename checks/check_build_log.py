"""Check the Lake build log from the project root."""

import json
from pathlib import Path
import re
import sys


manifest = json.loads(Path("lake-manifest.json").read_text())
lp = next(p for p in manifest["packages"] if p["name"].strip("«»") == "lattice-probability")
dependency_warnings_allowed = lp["rev"] == "10ba33c47477b94c8a178b8869871b75d32a0c6e"
packages = Path(manifest["packagesDir"]).resolve()
roots = [packages / p["name"].strip("«»") for p in manifest["packages"]]


def dependency_source(filename):
    source = Path(filename)
    if packages in source.resolve().parents:
        return True
    return not source.is_absolute() and not source.exists() and any(
        (root / source).is_file() for root in roots
    )


allowed = 0
errors = []
with Path(sys.argv[1]).open() as log:
    for line in log:
        line = re.sub(r"\x1b\[[0-9;]*m", "", line.rstrip())
        if re.search(r"^error:|declaration uses .sorry|sorryAx", line, re.I):
            errors.append(line)
        elif line.startswith("warning:"):
            warning = re.match(r"warning: (.+?\.lean):\d+:\d+:", line)
            if dependency_warnings_allowed and warning and dependency_source(warning[1]):
                allowed += 1
            else:
                errors.append(line)

if errors:
    sys.exit("\n".join(errors))
print(f"Zero project warnings. Dependency warnings in the build log: {allowed}.")
