#!/bin/bash
# (root) Pinned jury CLIs on the EDA VM: codex (OpenAI) and kimi-code (Moonshot), via npm
# into /opt/node. The loop's jury calls the vendor APIs (hard-capped); these CLIs are for
# the plan-review jury form and are recorded for parity.
#   sudo bash provision_jury_clis.sh <codex-version> <kimi-version>
set -euxo pipefail
CV="${1:?codex version}"; KV="${2:?kimi version}"
export PATH=/opt/node/bin:$PATH
npm install -g --no-fund --no-audit "@openai/codex@$CV" "@moonshot-ai/kimi-code@$KV"
ln -sf /opt/node/bin/codex /usr/local/bin/codex; ln -sf /opt/node/bin/kimi /usr/local/bin/kimi
codex --version; kimi --version
echo JURY_CLIS_DONE
