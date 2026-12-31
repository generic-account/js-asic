#!/usr/bin/env bash
# certify.sh's regression (W5f): a fake validator proves one image and
# hangs on the other: the first's line, the second's TIMEOUT, exit 1.
set -u
D=$(mktemp -d); trap 'rm -rf "$D"' EXIT
touch "$D/a.ok.ccert" "$D/b.hang.ccert"
cat > "$D/fakecc" <<'X'
#!/usr/bin/env bash
case "$1" in *hang*) sleep 30 ;; *) printf '%-32s PROVED (functional + timing, unbounded: 1 modes, 1 paths, 1 queries) 0.0 s\n' a.ok ;; esac
X
chmod +x "$D/fakecc"
out=$(bash "$(dirname "$0")/certify.sh" "$D/fakecc" "$D" 1); r=$?
echo "$out"
echo "$out" | grep -q '^a.ok .*PROVED (' || { echo "FAIL: no PROVED line"; exit 1; }
echo "$out" | grep -q '^b.hang .*TIMEOUT after 1 s' || { echo "FAIL: no TIMEOUT line"; exit 1; }
echo "$out" | grep -q 'certify: 2 images, 1 PROVED' || { echo "FAIL: no summary"; exit 1; }
[ $r = 1 ] || { echo "FAIL: exit $r, want 1"; exit 1; }
echo "ok   certify.sh: per-image timeout and streamed results"
