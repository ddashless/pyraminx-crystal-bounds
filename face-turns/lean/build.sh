# Builds the runs one after the other, because each needs much memory, then the final theorem.
set -e
for i in $(seq 0 8); do
  lake build Crystal.Runs.R$i
done
lake build Crystal.Main
