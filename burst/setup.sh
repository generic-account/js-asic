#!/bin/bash
# Burst environment for js-asic: OCaml 5.3 opam switch (from burst/opam-switch.export) and oss-cad-suite
# (yosys, sby, abc, rIC3, eqy, z3, bitwuzla, cvc5, iverilog, verilator). Idempotent; everything lives in $BURST_ENV.
set -euo pipefail
E="${BURST_ENV:?}"
mkdir -p "$E/bin"
export PATH="$E/bin:$E/oss-cad-suite/bin:$PATH"
if ! command -v opam >/dev/null; then
  curl -fsSL -o "$E/bin/opam" https://github.com/ocaml/opam/releases/download/2.3.0/opam-2.3.0-x86_64-linux
  chmod +x "$E/bin/opam"
fi
if ! command -v bwrap >/dev/null || ! command -v unzip >/dev/null || ! dpkg -s libgmp-dev >/dev/null 2>&1; then
  (sudo -n apt-get update -qq && sudo -n apt-get install -y -qq libgmp-dev bubblewrap pkg-config m4 unzip build-essential git rsync curl zlib1g-dev libffi-dev) || (apt-get update -qq && apt-get install -y -qq libgmp-dev bubblewrap pkg-config m4 unzip build-essential git rsync curl zlib1g-dev libffi-dev) || true
fi
export OPAMROOT="$E/opam" OPAMYES=1 OPAMCOLOR=never OPAMCONFIRMLEVEL=unsafe-yes
if [ ! -f "$E/opam/.ready" ]; then
  opam init --bare --disable-sandboxing -n
  opam switch create js-asic --empty
  opam switch import --switch js-asic burst/opam-switch.export -j "$(nproc)"
  touch "$E/opam/.ready"
fi
if [ ! -x "$E/oss-cad-suite/bin/yosys" ]; then
  curl -fsSL -o /tmp/ocs.tgz https://github.com/YosysHQ/oss-cad-suite-build/releases/download/2026-12-14/oss-cad-suite-linux-x64-20261214.tgz
  tar -C "$E" -xzf /tmp/ocs.tgz && rm /tmp/ocs.tgz
fi
opam exec --switch js-asic -- ocaml -version
yosys -V
