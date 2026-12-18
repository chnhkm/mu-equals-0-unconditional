# μ = 0 (analytic, cyclotomic, large primes): Lean 4 formal specification — Phase 1

Formal specification of the manuscript *Vanishing of cyclotomic analytic μ-invariants at large
primes*, against Mathlib + Tau Ceti only.

## Pinned environment
* Lean `v4.37.0` (`lean-toolchain`)
* Tau Ceti tag `main-2026-12-16` = commit `5eceea9073037a033fd61c84f586d182422eb7f2` (`lakefile.toml`)
* Mathlib `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` (inherited from Tau Ceti; `lake-manifest.json`)

```bash
lake exe cache get                      # Mathlib cache
lake cache get --package=TauCeti        # Tau Ceti trusted cache
LAKE_ARTIFACT_CACHE=true lake build Challenge
lake comparator --json
```

## Files
* `Challenge.lean` — all definitions (complete, axiom-clean) and 32 target theorems (`sorry`).
* `Solution.lean` — Phase 2 workspace: verbatim copy of the challenge (proofs still `sorry`).
* `comparator.json` — all 32 theorems, no definition holes, axioms `propext`, `Quot.sound`, `Classical.choice`.
* `Correspondence.md`, `Blueprint.md`, `MissingMath.md` — audit documents.

## Validation actually run (Phase 1)
* `lake build Challenge`: success (only `sorry` warnings and module-system import notices).
* `#print axioms` on all 45 definitions/instances: each depends only on `propext`, `Classical.choice`, `Quot.sound`.
* `lake comparator --json` (sandboxed with bubblewrap; run as root in the container, contrary to
  comparator requirement 5): `build_challenge`, `build_solution`, `export_*`, `compare_statements`:
  success; `check_axioms`: failure (`sorryAx`) — expected, no proofs yet. Verdict: rejected.

## Open review questions (to settle before freezing the challenge)
* **Q1 (R1)** Sign `(-1)^⌈j/2⌉` in `IsSignedInterpolant`, derived from Pollack's normalisation.
* **Q2 (R2)** `afe` asserts an unnamed root number `w = ±1`; name it via `Newform.frickeSign`?
* **Q3 (R3)** Modularity enters as the hypothesis object `F, hF`; `exists_denominator` additionally
  needs the modular parametrization. Keep as is, or replace `Ω` by the period of `f`?
* **Q4** Scope: are lemmas stated for all large primes (as here) acceptable, and should internal
  inequalities of §3 proofs ((avg), short/long blocks) also become targets?

## Freeze (start of Phase 2)
The challenge was frozen at the start of Phase 2. It must not be modified:
* `Challenge.lean` sha256 `949eb8704d37b6339aa6bb1ec36858c9fa99ed0bf034e010cd7183e7a7757808`
* `comparator.json` sha256 `1d5eb0f3ee966147586a54416c85c488484ec07ffc9e56d6b3931812fac66c06`

## Phase 2 progress (`Solution.lean`)
Proved, each axiom-clean (`#print axioms`: `propext`, `Classical.choice`, `Quot.sound`):
`ap_eq_zero_of_dvd`, `unitRoot_spec`, `delta_reduction_bijective`,
`generator_generates_quotient`, `spacing`, `ordinaryInterpolant_unique`,
`signedInterpolant_unique`, `Xchars_facts`, `gap_of_ordinary`, `gap_of_signed`, `integrableOn_modSym`, `birch`, `fourier`, `height_packing`, `tame_rank_le_two`, `tail`, `lattice_count`, `lemma3_span`, `individual` (19 / 32).

Proved from other targets (the proof is complete, but it uses targets that are still `sorry`):
* `main_theorem`, by the descent of the final section of the manuscript. It rests exactly on
  `afe`, `exists_denominator`, `exists_ordinaryInterpolant`, `exists_signedInterpolant`,
  `lemma1_admissible`, `lemma1_amplify`, `line_bound` and the deferred input
  `rankinSelberg_lower` (below). Because its proof uses the lemmas of §3–§5, `main_theorem` is
  placed at the end of `Solution.lean`.
* `mix` (§4, (mix)). It rests exactly on `afe`, `line_bound` and `rankinSelberg_lower`.
  The mixed moment is `MixG.mixed`; the lower bound `𝔼_χ|P_U|² ≫ log U` is `MixL.lowerL`
  (the amplifier of the manuscript); the upper bound is `MixU.upper`. See `Blueprint.md` §9.
* `lemma2_lower` (Lemma 2), from `mix`, `spacing` and `fourier`. It rests exactly on `afe`,
  `line_bound` and `rankinSelberg_lower`.
* `lemma4_up4` (Lemma 4), from `line_bound` and the proved `individual`, `lemma3_span`,
  `lattice_count`, `tame_rank_le_two`, `height_packing`. It rests exactly on `line_bound`. The proof follows the manuscript; the differences are listed in
  `Blueprint.md` §6.

**Deferred input (not a challenge target).** `rankinSelberg_lower` in `Solution.lean` states the
Rankin–Selberg lower bound `∑_{n ≤ x} |λ_f(n)|²/n ≥ c log x` (`x ≥ x₀`, some `c > 0`) for every
newform of weight 2. Its proof is `sorry`, deferred by agreement; it is the only `sorry` in
`Solution.lean` outside the challenge targets. See `MissingMath.md` C5.

`scripts/SorryDeps.lean` prints, for every target, the unproved targets it rests on
(`lake env lean scripts/SorryDeps.lean`).

Latest `lake comparator`: `compare_statements` succeeds; `check_axioms` fails on `sorryAx`,
from the 9 targets that are still `sorry` (`exists_denominator`, `modSymRat_cast`,
`ap_eq_LFunction`, `exists_ordinaryInterpolant`, `exists_signedInterpolant`, `line_bound`,
`lemma1_amplify`, `lemma1_admissible`, `afe`) and from `rankinSelberg_lower`.

`Solution.lean` has more imports than `Challenge.lean`. One of them makes the instance
`IsDomain.of_isSimpleRing` available, and instance search inside the definition `Xchars` then finds
it, so the auxiliary proof `Xchars._proof_1` no longer matched the challenge. `Solution.lean` erases
that instance for the definition `Xchars` alone (`attribute [-instance] IsDomain.of_isSimpleRing in`);
the definition's text is unchanged.

`Solution.lean` also imports `TauCeti.NumberTheory.ModularForms.Newforms.FullEigenform` (Hecke
multiplicativity and the prime-power recurrence at every prime) and
`TauCeti.NumberTheory.Mertens.Basic` (Mertens' second theorem), both used by the amplifier in
(mix). The first brings Mathlib's representation-theory `Rep` into scope, so the auxiliary
predicate `RankAux.Rep` is now written with its namespace outside `RankAux`; no statement changed.
