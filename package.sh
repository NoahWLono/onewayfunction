#!/usr/bin/env bash
# Produce a source distribution only after the clean build, replay and
# rebuild of the extracted files succeed. Run from the checked-out project.
set -euo pipefail
cd "$(dirname "$0")"
project="$PWD"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/owf/paper" "$work/typeset" "$work/extracted"
cp -r OWF OWF.lean Audit.lean Replay.lean ./*.md .gitignore verify.sh package.sh \
  lean-toolchain lakefile.toml lake-manifest.json "$work/owf/"
cp paper/report.tex paper/report.pdf paper/references.bib "$work/owf/paper/"
cd "$work/owf"
./verify.sh > verify.log
tail -1 verify.log
lake env lean --run Replay.lean > replay.log
cat replay.log
cd "$work"
zip -q -r owf-lean.zip owf -x 'owf/.lake/*'
unzip -tq owf-lean.zip
unzip -q owf-lean.zip -d extracted
cd extracted/owf
./verify.sh > "$work/extracted-check.log"
tail -1 "$work/extracted-check.log"
cp paper/report.tex paper/references.bib "$work/typeset/"
cd "$work/typeset"
latexmk -pdf -interaction=nonstopmode -halt-on-error report.tex > "$work/typeset.log"
if grep -E 'Overfull|Warning|^!' report.log; then
  echo 'Review the LaTeX diagnostics before packaging.' >&2
  exit 1
fi
pdftotext -layout report.pdf "$work/rebuilt.txt"
pdftotext -layout "$work/extracted/owf/paper/report.pdf" "$work/original.txt"
cmp "$work/rebuilt.txt" "$work/original.txt"
cd "$project"
mkdir -p dist
cp "$work/owf/"{verify.log,replay.log} .
cp "$work/owf-lean.zip" dist/
sha256sum dist/owf-lean.zip paper/report.pdf paper/report.tex paper/references.bib \
  verify.log replay.log RESEARCH.md > dist/SHA256SUMS
sha256sum -c dist/SHA256SUMS
