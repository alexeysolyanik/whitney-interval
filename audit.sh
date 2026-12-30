#!/bin/sh
# Print the axioms of the main declarations. Run after `lake build`.
# The results go to the folder audit-output, one file for each group.
set -e
cd "$(dirname "$0")"
mkdir -p audit-output
for file in tools/maximum/Audit*.lean; do
  name=$(basename "$file" .lean)
  lake env lean "$file" > "audit-output/$name.txt" 2>&1 || { echo "failed: $name"; exit 1; }
done
if grep -h "depends on axioms" -A3 audit-output/*.txt | tr -d '\n' | grep -qE "sorryAx|ofReduceBool|trustCompiler"; then
  echo "an unexpected axiom was found"; exit 1
fi
echo "axiom queries: $(cat audit-output/*.txt | grep -cE "depends on axioms|does not depend on any axioms")"
