#!/bin/bash
# GDS environment, all in $BURST_ENV (cached by burst on this file's hash):
#   nix-portable v012 (bwrap) with the LibreLane 3.1.0 flake closure (OpenROAD 26.4, Yosys 0.72, Magic 8.3.706,
#   KLayout 0.30.14, Netgen 1.5.336, Verilator), substituted from nix-cache.fossi-foundation.org;
#   the IHP PDK at LibreLane's pinned version (ihp-sg13 e73adb40...) via ciel into $BURST_ENV/pdk;
#   tt-support-tools at a pinned commit (tile DEFs, precheck) and a venv with precheck's Python deps.
# Same versions as the local ~/.local/opt/ll/ll wrapper. Idempotent: each part is skipped when present.
set -euo pipefail
E="${BURST_ENV:?}"
mkdir -p "$E/bin"
# bwrap needs unprivileged user namespaces (Ubuntu 24.04 restricts them through AppArmor).
sudo -n sysctl -qw kernel.apparmor_restrict_unprivileged_userns=0 2>/dev/null || true
sudo -n sysctl -qw kernel.unprivileged_userns_clone=1 2>/dev/null || true
NP="$E/bin/nix-portable"
if [ ! -x "$NP" ]; then
  curl -fsSL -o "$NP.tmp" https://github.com/DavHau/nix-portable/releases/download/v012/nix-portable-x86_64
  echo "b409c55904c909ac3aeda3fb1253319f86a89ddd1ba31a5dec33d4a06414c72a  $NP.tmp" | sha256sum -c -
  chmod +x "$NP.tmp" && mv "$NP.tmp" "$NP"
fi
. ./env.sh
if [ ! -f "$E/ll.path" ]; then
  out=$(np nix build --no-link --print-out-paths "$LL_FLAKE")
  echo "$out" | tail -1 > "$E/ll.path"
  # magic and klayout for precheck (the librelane wrapper puts them on its own PATH only)
  np nix path-info -r "$(cat "$E/ll.path")" > "$E/closure.txt"
fi
LLP=$(cat "$E/ll.path")
if [ ! -d "$E/pdk/ihp-sg13cmos5l" ]; then
  CIEL=$(grep -- '-ciel-[0-9.]*$' "$E/closure.txt" | head -1)
  np "$CIEL/bin/ciel" enable --pdk-root "$E/pdk" --pdk-family ihp-sg13 e73adb4045731ddec21634146d536380057f6a26
fi
if [ ! -d "$E/tt/.git" ]; then
  rm -rf "$E/tt"
  git clone -q https://github.com/TinyTapeout/tt-support-tools "$E/tt"
  git -C "$E/tt" checkout -q 18d837117bb87eb958fb0bd8702b498aed1652f7
fi
if [ ! -x "$E/venv/bin/python" ]; then
  uv venv -q --python 3.12 "$E/venv"
  uv pip install -q -p "$E/venv" -r "$E/tt/precheck/requirements.txt"
fi
np "$LLP/bin/librelane" --version
"$E/venv/bin/python" -c 'import klayout.db, gdstk; print("klayout", klayout.db.__version__ if hasattr(klayout.db,"__version__") else "ok")'
