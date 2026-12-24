# Source in burst tasks: puts the cached OCaml switch and oss-cad-suite on PATH.
E="${BURST_ENV:?}"
export OPAMROOT="$E/opam" OPAMSWITCH=js-asic
export PATH="$E/opam/js-asic/bin:$E/oss-cad-suite/bin:$E/bin:$PATH"
