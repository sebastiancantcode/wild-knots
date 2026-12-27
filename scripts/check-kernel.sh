#!/usr/bin/env bash
# From the project root, after 'lake build'. Requires leanexport and nanoda_bin.
set -euo pipefail
cd "$(dirname "$0")/.."

targets=(
  WildKnot.cardinal_path_components_embeddings_product_of_open
  WildKnot.cardinal_path_components_embeddings_circle_prod_sphere
  WildKnot.Rolfsen.cardinal_path_components_embeddings_circle_sphere
  WildKnot.Rolfsen.not_pathConnectedSpace_embeddings_circle_sphere
  WildKnot.cardinal_path_components_embeddings_torus_four_sphere
)

printf 'Exporting %s\n' "${targets[@]}"
lake env leanexport Product -- "${targets[@]}" > .lake/build/components.jsonl
lake env nanoda_bin verification/nanoda.json
