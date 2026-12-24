# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# This source code is licensed under the MIT license found in the
# LICENSE file in the root directory of this source tree.

"""List this project's Daytona sandboxes: which machine launched each, its task, state, size and age.

    uv run python scripts/list_sandboxes.py            # every sandbox with the label project=mfl
    uv run python scripts/list_sandboxes.py server-b   # only those launched with MFL_WORKER=server-b

It only reads. Needs DAYTONA_API_KEY. Before deleting anything on a shared account, check the worker column: a sandbox
without your worker name is someone else's.
"""

import datetime
import json
import os
import sys
import urllib.parse
import urllib.request

labels = {"project": "mfl", **({"worker": sys.argv[1]} if len(sys.argv) > 1 else {})}
url = "https://app.daytona.io/api/sandbox?" + urllib.parse.urlencode({"labels": json.dumps(labels)})
request = urllib.request.Request(url, headers={"Authorization": "Bearer " + os.environ["DAYTONA_API_KEY"]})
with urllib.request.urlopen(request, timeout=30) as response:
    found = json.load(response)
sandboxes = found.get("items", found) if isinstance(found, dict) else found
now = datetime.datetime.now(datetime.UTC)
print(f"{len(sandboxes)} sandboxes with {labels}")
for sandbox in sorted(sandboxes, key=lambda s: s.get("createdAt") or ""):
    tags = sandbox.get("labels") or {}
    created = datetime.datetime.fromisoformat((sandbox.get("createdAt") or now.isoformat()).replace("Z", "+00:00"))
    what = tags.get("harbor.environment_name", tags.get("mfl.role", ""))
    print(
        f"  {sandbox['id'][:8]}  worker {tags.get('worker', '-'):12}  {sandbox.get('state', '?'):18}  "
        f"{sandbox.get('target', '?'):18}  {sandbox.get('gpu', 0)} GPUs {sandbox.get('cpu', '?'):>3} CPUs  "
        f"{(now - created).total_seconds() / 60:6.0f} min  {what}"
    )
