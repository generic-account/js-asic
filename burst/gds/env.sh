# Sourced by setup.sh and task.sh: nix-portable inside $BURST_ENV, and `np CMD...` runs CMD in its store namespace.
E="${BURST_ENV:?}"
export NP_RUNTIME="${NP_RUNTIME:-bwrap}"  # Colab: NP_RUNTIME=proot if bwrap has no user namespaces NP_LOCATION="$E" NP_GIT="$(command -v git)"
LL_FLAKE='github:librelane/librelane/3.1.0'
NIXOPTS=(--extra-experimental-features 'nix-command flakes'
  --option extra-substituters https://nix-cache.fossi-foundation.org
  --option extra-trusted-public-keys 'nix-cache.fossi-foundation.org:3+K59iFwXqKsL7BNu6Guy0v+uTlwsxYQxjspXzqLYQs=')
np() {
  if [ "$1" = nix ]; then shift; "$E/bin/nix-portable" nix "${NIXOPTS[@]}" "$@"
  else "$E/bin/nix-portable" nix "${NIXOPTS[@]}" shell "$(dirname "$(dirname "$1")")" --command "$@"; fi
}
