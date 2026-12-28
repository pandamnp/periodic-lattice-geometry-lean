#!/usr/bin/env bash
# Locally replays unchanged source on an already installed pinned Linux toolchain.
# No download, dependency install, network request, or mutation of input files.
set -euo pipefail
root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
[[ $(uname -s) = Linux && $(uname -m) = x86_64 ]] || { echo 'Unsupported verifier platform; expected Linux x86_64.' >&2; exit 1; }
lean=${LEAN_BIN:-$(command -v lean || true)}
[[ -n "$lean" && -x "$lean" ]] || { echo 'Set LEAN_BIN to the already-installed, pinned Lean executable.' >&2; exit 1; }
lean=$(realpath -- "$lean")
expected='db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00'
actual=$(sha256sum -- "$lean" | cut -d' ' -f1)
[[ "$actual" = "$expected" ]] || { echo 'Lean executable digest mismatch.' >&2; exit 1; }
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
mkdir -p "$work/home" "$work/tmp" "$work/src"
lean_run() {
  env -i HOME="$work/home" TMPDIR="$work/tmp" PATH="$(dirname -- "$lean"):/usr/bin:/bin" LEAN_PATH=. "$lean" "$@"
}
version=$(lean_run --version)
[[ "$version" = 'Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)' ]] || { echo 'Lean version/commit mismatch.' >&2; exit 1; }
echo "$version"
printf 'Lean executable SHA-256 %s\n' "$actual"
(cd "$root" && sha256sum --strict -c SOURCES.sha256)
cp -- "$root"/src/{Tube,Spatial,Temporal,Caps}.lean "$work/src/"
cp -- "$root/SOURCES.sha256" "$work/"
(cd "$work" && sha256sum --strict -c SOURCES.sha256)
cd "$work/src"
for module in Tube Spatial Temporal Caps; do
  echo "CHECK $module.lean: --trust=0 -DwarningAsError=true -j2"
  lean_run --trust=0 -DwarningAsError=true -j2 -o "$module.olean" "$module.lean" > "$module.log" 2>&1 || { cat "$module.log"; exit 1; }
  cat "$module.log"
  echo "PASS $module.lean exit=0"
done
python3 -I - <<'PY'
from pathlib import Path
import re
modules = ('Tube','Spatial','Temporal','Caps')
allowed = {'propext','Classical.choice','Quot.sound'}
expected_names = []
reports = {}
counts = {}
for m in modules:
    source = Path(f'{m}.lean').read_text()
    namespace = re.search(r'^namespace (\w+)',source,re.M).group(1)
    names = re.findall(r'^#print axioms ([\w.]+)\s*$',source,re.M)
    expected_names.extend(n if '.' in n else f'{namespace}.{n}' for n in names)
    for line in Path(f'{m}.log').read_text().splitlines():
        match = re.fullmatch(r"'([\w.]+)' depends on axioms: \[(.*)\]",line)
        no_axiom = re.fullmatch(r"'([\w.]+)' does not depend on any axioms",line)
        if match:
            name, raw_axioms = match.groups()
            axioms = set(a.strip() for a in raw_axioms.split(',') if a.strip())
        elif no_axiom:
            name, axioms = no_axiom.group(1), set()
        else:
            if 'depends on axioms' in line or 'does not depend on any axioms' in line:
                raise SystemExit('Unexpected axiom output format')
            continue
        if name in reports or not axioms <= allowed:
            raise SystemExit(f'Duplicate/nonstandard axiom report: {name} {sorted(axioms)}')
        reports[name] = axioms
        k=tuple(sorted(axioms))
        counts[k]=counts.get(k,0)+1
if len(expected_names)!=40 or len(set(expected_names))!=40:
    raise SystemExit("Unexpected number of requested axiom reports")
if set(reports)!=set(expected_names):
    raise SystemExit(f'Axiom coverage mismatch: missing={set(expected_names)-set(reports)} unexpected={set(reports)-set(expected_names)}')
print('AXIOM AUDIT PASS: 40/40 expected reports; no nonstandard axioms reported.')
for k,v in sorted(counts.items()): print(f'  {v:2} endpoints: {", ".join(k) if k else "none"}')
PY
printf 'REPLAY PASS: 4/4 modules, trust-zero, warnings-as-errors. Standalone claims only.\n'
