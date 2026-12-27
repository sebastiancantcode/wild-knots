# Verifying the formalization

[Main theorem](../Product/Components.lean#L77) · [Exact statements](../Check.lean) · [Lean output](lean.txt) · [Nanoda output](nanoda.txt) · [Source counts](coverage.txt)

The paper and the formalization establish the same main theorem. The [proof guide](../docs/proof.md) explains where the paper abbreviates an argument or uses a different construction. The checks below apply to the Lean declarations.

## Lean

Install [Elan](https://github.com/leanprover/elan#installation). Run the commands from the repository root. The first build needs network access for the toolchain and dependencies. Keep the checked-in [manifest](../lake-manifest.json).

| Input | Version or revision |
| --- | --- |
| Lean | [4.37.0-rc1](../lean-toolchain) |
| Tau Ceti | [`e0c9948`](https://github.com/TauCetiProject/TauCeti/tree/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c) |
| Mathlib | [`9a422c5`](https://github.com/leanprover-community/mathlib4/tree/9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52) |

```sh
bash scripts/verify.sh
```

The [script](../scripts/verify.sh) prints the Lean version and runs `lake build`, `lake env lean Check.lean` and `lake env lean Audit.lean`. To reduce the first build time, you can first run `lake exe cache get` for Mathlib and `lake cache get --package=TauCeti` for Tau Ceti. Cache availability varies by revision. Lake builds missing modules from source.

[Check.lean](../Check.lean) checks the main theorem, the closed manifold case, the two conclusions for the circle and the torus example. It spells out the spaces in Mathlib types, including the dimensions of the ambient spheres.

[Audit.lean](../Audit.lean) examines the dependencies of **11,806 declarations across 380 project modules**, including private and generated declarations. It fails on any axiom outside the following list.

| Axiom | Meaning |
| --- | --- |
| `propext` | Propositional extensionality |
| `Classical.choice` | Classical choice |
| `Quot.sound` | Soundness of quotients |

The [recorded run](lean.txt) used an incremental build. The number of build jobs and timings can vary.

## Independent kernel check

With [lean4export](https://github.com/leanprover/lean4export) and [Nanoda](https://github.com/ammkrn/nanoda_lib) installed, run the following after the Lean build. The recorded versions were `lean4export 3.1.0` and `nanoda_bin 0.4.31`.

```sh
bash scripts/check-kernel.sh
```

The [script](../scripts/check-kernel.sh) exports the five named theorems and their transitive dependencies to `.lake/build/components.jsonl`. Nanoda checks this export with the [same axiom allowlist](nanoda.json). The export includes the necessary declarations from external libraries. Its scope differs from the library-wide Lean audit above.

Nanoda [checked 66,429 declarations with no errors](nanoda.txt). The [SHA-256 digest](checksum.txt) identifies the export used for this run. The large JSONL file is generated locally and excluded from Git.

## Inspect the dependency graph

[Reach.lean](../scripts/Reach.lean) follows the project constants in a declaration’s type and proof body. For example, the following prints the main theorem among the dependencies of the circle corollary.

```sh
lake env lean --run scripts/Reach.lean Product.Rolfsen \
  WildKnot.Rolfsen.cardinal_path_components_embeddings_circle_sphere --list \
  | grep -F WildKnot.cardinal_path_components_embeddings_product_of_open
```

To reproduce the [main theorem’s declaration list](counts/product.tsv) and [source counts](coverage.txt), run

```sh
lake env lean --run scripts/Reach.lean Product.Components \
  WildKnot.cardinal_path_components_embeddings_product_of_open --list \
  > .lake/build/product.tsv
python3 scripts/measure.py Product.Components .lake/build/product.tsv
```

The columns are module, declaration, first line and last line. A zero span indicates that Lean recorded no source range. The count includes each covered line once, even if several declarations overlap. It excludes dependencies outside this project. The [earlier circle-only records](history/README.md) are preserved separately.
