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

## Status (2026-12-18): only cited results remain

Every argument of the manuscript itself is formalized. The only `sorry`s left in `Solution.lean` are
results the manuscript uses without proof.

Cited inputs, stated separately in `Solution.lean` (not challenge targets):

| Declaration | Source |
|---|---|
| `deligne_bound` | Deligne: `|λ_f(n)| ≤ d(n)` |
| `twist_fricke` | functional equation of the primitive twist (Iwaniec–Kowalski, Prop. 14.20) |
| `assing_shifted` | Assing, *Unipotent mixing for general moduli*, Prop. A.1 |
| `blomerMichel_sieve` | Blomer–Michel, *The unipotent mixing conjecture*, Cor. 3.1 |

Challenge targets still `sorry` (existence of objects from the literature):

| Target | Source |
|---|---|
| `exists_denominator` | modular parametrization and Manin–Drinfeld |
| `exists_ordinaryInterpolant` | Mazur–Tate–Teitelbaum `p`-adic L-function |
| `exists_signedInterpolant` | Pollack's signed `p`-adic L-functions |

The other 29 of the 32 targets are proved: 20 axiom-clean, and 9 (including `main_theorem`) from
the items above. `lake env lean scripts/SorryDeps.lean` lists, for every target, the unproved
declarations it rests on.

**For review.** The four cited inputs were formulated in this project, so their fidelity to the
papers needs checking. `assing_shifted` and `blomerMichel_sieve` are special cases of the
published statements (two evident misprints in Assing's statement read as intended, the implicit
`O(Y)` constant of Blomer–Michel made explicit); see `Correspondence.md`. The sign convention of
`twist_fricke` was checked only numerically (curve 11a, two characters modulo 7).

## Phase 2 progress (`Solution.lean`)
Proved, each axiom-clean (`#print axioms`: `propext`, `Classical.choice`, `Quot.sound`):
`ap_eq_zero_of_dvd`, `ap_eq_LFunction`, `unitRoot_spec`, `delta_reduction_bijective`,
`generator_generates_quotient`, `spacing`, `ordinaryInterpolant_unique`,
`signedInterpolant_unique`, `Xchars_facts`, `gap_of_ordinary`, `gap_of_signed`, `integrableOn_modSym`, `birch`, `fourier`, `height_packing`, `tame_rank_le_two`, `tail`, `lattice_count`, `lemma3_span`, `individual` (20 / 32).

**Cited inputs (not challenge targets).** The results the manuscript cites are stated in
`Solution.lean` as separately named theorems whose proofs are `sorry`, so that every argument of
the manuscript itself can be checked now and the citations proved later:
* `deligne_bound`: Deligne's bound `|λ_f(n)| ≤ d(n)` for a weight-2 newform.
* `twist_fricke`: the functional equation of the primitive twist, as the Fricke transformation
  `(f ⊗ χ)(i/(N q² u)) = w_E χ(N) τ(χ)²/q · N q² u² · (f ⊗ χ̄)(i u)` (Iwaniec–Kowalski,
  Prop. 14.20). Its sign and conjugation conventions were checked numerically for the curve 11a
  and an even and an odd character modulo 7.
* `assing_shifted`: Assing, *Unipotent mixing for general moduli*, Prop. A.1, for `f = g = F`,
  `θ = 7/64`, equal lengths and weights of product form `G(m₁, m₂) = W₁(m₁)W₂(m₂)` (a special
  case of the published statement). The printed support `[M₁, 2M₂] × [M₂, 2M₂]` and derivative
  bound `(P₂M₂)^j` are read as the intended `[M₁, 2M₁] × [M₂, 2M₂]` and `(P₂/M₂)^j`.
* `blomerMichel_sieve`: Blomer–Michel, *The unipotent mixing conjecture*, Cor. 3.1, for
  `f₁ = f₂ = F`, with the Ramanujan bound (3.4) `|λ_F(n)| ≤ τ(n)` as a hypothesis (discharged by
  `deligne_bound`) and the constant of `O(Y)` in the class `C_q(X, Y)` made explicit.

Proved from cited inputs and challenge targets (complete proofs that use `sorry`-ed declarations):
* `line_bound` (§2, (line)), from `deligne_bound` and Hecke's mean-square bound (Mathlib):
  `LineB.msq_mult` gives `∑_{l ≤ x}|λ(al)|² ≪ d(a)⁴ x`, then Cauchy–Schwarz on dyadic blocks.
* `afe` (§3, (afe)), from `twist_fricke`, by splitting the Mellin integral at `1/C`.
* `modSymRat_cast`, from `exists_denominator`.
* `rankinSelberg_lower` (`∑_{n ≤ x} |λ_f(n)|²/n ≥ c log x`), axiom-clean (`RS.rs_lower`): Tau Ceti's
  Rankin–Selberg residue formula `CuspForm.tendsto_sub_one_mul_setIntegral_norm_sq_mul_im`, the
  positivity of the Petersson norm, Parseval on horizontal lines (`RS.strip_eq`, which copies two
  private lemmas of `TauCeti/…/Petersson/RankinSelberg.lean`) and the Gamma integral give
  `(s - 1) ∑ |λ(n)|² n^{-s} ≥ c₀` near `s = 1`; with `∑_{n ≤ y}|λ(n)|² ≪ y` the comparison
  `RS.tauber` (dyadic blocks, `s = 1 + δ/log x`) gives the lower bound for every large `x`.
* `mix` (§4, (mix)), from `twist_fricke` and `deligne_bound`.
  The mixed moment is `MixG.mixed`; the lower bound `𝔼_χ|P_U|² ≫ log U` is `MixL.lowerL`
  (the amplifier of the manuscript); the upper bound is `MixU.upper`. See `Blueprint.md` §9.
* `lemma2_lower` (Lemma 2), from `mix`, `spacing` and `fourier`.
* `lemma4_up4` (Lemma 4), from `deligne_bound` (through `line_bound`) and the proved
  `individual`, `lemma3_span`, `lattice_count`, `tame_rank_le_two`, `height_packing`. The
  differences from the written proof are listed in `Blueprint.md` §6.
* `lemma1_amplify` (Lemma 1, (amplify)), from `afe`, `assing_shifted` and `deligne_bound`:
  short blocks `n ≤ q/p^40` (`SB.short_bound`: lattice count, fourth moment, line and tail
  bounds), long blocks (`LB.long_bound`: amplification by `𝒜`, the line part by (line) and
  (tail), the off-line part by `assing_shifted`, pairs divisible by `p` by Hecke's mean square),
  and the assembly `L1A.amplify_of`. See `Blueprint.md` §10.
* `lemma1_admissible` (Lemma 1, `9/10` admissible), from `lemma1_amplify` and
  `blomerMichel_sieve` (`AD.admissible_910`): at the level `j₀` with `log q ≍ p^{9/10}`, either
  at most `p^{1/3}` lattices `x ≡ ηy (mod q)` have a nonzero vector of size `< q^{1/400}` (then
  Blomer–Michel on the others, `AD.admiss_case2`), or there are more, and their short vectors
  give more than `p^{1/3}` roots of height `≤ q^{1/400}` at the level `j_*` near `j₀/2`, where
  (amplify) applies.
* `main_theorem`, by the descent of the final section of the manuscript. It rests exactly on
  the four cited inputs above (`deligne_bound`, `twist_fricke`, `assing_shifted`,
  `blomerMichel_sieve`) and the three existence targets
  `exists_denominator`, `exists_ordinaryInterpolant`, `exists_signedInterpolant`. It is placed
  at the end of `Solution.lean`.

Still `sorry` among the challenge targets: `exists_denominator` (modular parametrization,
Manin–Drinfeld), `exists_ordinaryInterpolant` (Mazur–Tate–Teitelbaum) and
`exists_signedInterpolant` (Pollack). Every other target is proved, either axiom-clean or from
the cited inputs.

`scripts/SorryDeps.lean` prints, for every target, the unproved targets it rests on
(`lake env lean scripts/SorryDeps.lean`).

Latest `lake comparator`: `compare_statements` succeeds; `check_axioms` fails on `sorryAx`,
from the 3 targets that are still `sorry` and the four cited inputs above.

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
