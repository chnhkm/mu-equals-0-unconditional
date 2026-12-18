# Blueprint

## 1. Classification of the manuscript's content

**(a) Mathlib.** `WeierstrassCurve` (with `IsElliptic`, `minimal`, `reduction`, `HasGoodReduction`, `LFunction`), `UpperHalfPlane`, `CuspForm`, `qExpansion`, `ModularForm.L` (entire `L`-function of a cusp form via Mellin), `DirichletCharacter` (`IsPrimitive`, `Even`), `gaussSum`, `ZMod.stdAddChar`, `ℤ_[p]`, `ℚ_[p]`, `ℂ_[p]`, `PadicInt.toZModPow`, `PowerSeries`, Weierstrass preparation and division, `Polynomial.cyclotomic`, `hensels_lemma`, `NumberField.absLogHeight₁`, the Northcott property, the product formula, `Height.logHeight₁` with its sum and product inequalities, Minkowski.

**(b) Tau Ceti** (pinned at tag `main-2026-12-16`, commit `5eceea9`). `HeckeRing.GL2.Newform`, `WeierstrassCurve.IsNewformOf`, strong multiplicity one across levels, `neronLattice`, `Submodule.leastPositiveRealPeriod`, `HasGoodReductionAt`, `frobeniusTrace`, the Hasse bound, `CuspForm.twist` with its coefficients, the functional equation for Fricke-completed `L`, `cuspIntegral`, the `unitsPrincipal` subgroups, `PowerSeries.muInvariant`, `levelCoordinate` (`ℤ_p⟦T⟧/ω_n ≅ ℤ_p[ℤ/p^n]`), signed control polynomials `ω_n^±`, the divisor bound and divisor moments, lattice point counting, Selberg-sieve basics, absolute-height inequalities, and `Iwasawa.muInvariant`.

**(c) Existing results that need new formalization.** See MissingMath.md for details. They are:
- the modularity theorem (needed only for non-vacuity);
- the modular parametrization, Manin–Drinfeld and the Manin constant (for `D`);
- the Mazur–Tate–Teitelbaum construction and Pollack's signed series;
- Birch's formula;
- the approximate functional equation for twists;
- Deligne's bound (weight 2: Eichler–Shimura + Weil, i.e. Hasse for `E` plus modularity of coefficients);
- the Rankin–Selberg asymptotic `Σ_{n≤x}|λ_f(n)|² ≍ x`;
- Assing's shifted-convolution estimate [As, Prop A.1];
- the Blomer–Michel sieve [BM, Cor 3.1];
- the height packing lemma (standard).

**(d) New definitions of the manuscript.** `S(a)`, `S°`, `𝒳`, `M(q)`, admissibility, tame fractions, `P_U`, `T_U`, `J`, `R₀`, plus the interpolation characterizations of the `p`-adic series used here.

**(e) New results of the manuscript.** (gap) and its derivation, (spacing), (fourier), (tail), the rank and packing claims of §2, Lemmas 1–4, (mix), (individual), and the descent proof of the Theorem.

**(f) Gaps and ambiguities.** See Correspondence.md §8 (R1–R5) and §4 below.

## 2. Dependency graph

```
                              modularity (ext, non-vacuity only)
                                        │
 exists_denominator ◄── modular param., Manin–Drinfeld (ext)
        │
        ├──► modSymRat_cast
        │
 unitRoot_spec (Hensel) ─┐
 ordinaryInterpolant_unique / signedInterpolant_unique (Weierstrass prep.)
 exists_ordinaryInterpolant (MTT, ext) / exists_signedInterpolant (Pollack, ext)
        │
 delta_reduction_bijective, generator_generates_quotient, Xchars_facts
        │
 birch (Gauss identity + Mellin at s=1)
        │
 gap_of_ordinary / gap_of_signed  ◄── interpolation + exists_denominator + Φ_{p^{j-1}} mod p
        │
 spacing (combinatorial; uses GapProperty)
 fourier ◄── birch, Xchars_facts
        │
 §2: height_packing ─► tame_rank_le_two ─► tail
     line_bound ◄── Deligne + Rankin–Selberg (ext)
     lattice_count (geometry of numbers)
        │
 §3: afe (functional equation of twists, ext)
     lemma1_amplify ◄── afe, line_bound, tail, lattice_count, Assing (ext), divisor moments
     lemma1_admissible ◄── lemma1_amplify, Blomer–Michel sieve (ext), lattice_count
        │
 §4: mix ◄── line_bound, tail, afe (dual term), Gauss sums, Rankin–Selberg lower bound (deferred), Mertens (TC)
     lemma2_lower ◄── mix, fourier, spacing, Hölder
        │
 §5: lemma3_span ◄── tame_rank_le_two, height_packing, product formula (formally: resultants)
     individual ◄── cusp-form sup bound y|f| < ∞, Parseval, Rankin–Selberg
     lemma4_up4 ◄── individual, lemma3_span, lattice_count, tame_rank_le_two
        │
 §6: main_theorem ◄── exists_* (L ≠ 0 junk excluded), gap_of_*, lemma1_admissible,
                        lemma1_amplify, lemma2_lower, lemma4_up4, height_packing,
                        ap_eq_zero_of_dvd, ap_eq_LFunction
```

**Proof of `main_theorem` (§6), as it will be assembled in Phase 2.**
1. Argue by contradiction: there is an infinite set `P` of good primes, all of one type (ordinary, plus or minus), on which μ ≠ 0. Fix `D` from `exists_denominator`.
2. Use `exists_*` to show the series is a genuine interpolant, then `gap_of_*` to obtain (gap) for every `j` of the parity `e` (even for ordinary/plus, odd for minus).
3. Let `σ := inf {s : IsAdmissible F P e s}`. By `lemma1_admissible`, `1/3 ≤ σ ≤ 9/10`.
4. For admissible `s` and `(3s−1)/2 < β < s`: `lemma2_lower` + `lemma4_up4` give `R₀ ≫ p^{1/3 + (1+2β−3s)/3}`.
5. Descent, `σ > 1/3` impossible: products of `k ≍ p^{s'−β}` representatives give `m ≫ p^{1/3+s'−β}` roots of height `≤ q'^{1/100}`. Then `lemma1_amplify` at `q'` makes `s'` admissible, contradicting `s' < σ`.
6. With `s < 7/18`, `β = 1/12`: the rank of the representatives is `≤ 3` (product counting), so `height_packing` gives `R₀ ≪ p^{1/4}`. This contradicts step 4.

## 3. Order of formalization (Phase 2)

1. **Algebraic §1**:
   - `unitRoot_spec`, `delta_reduction_bijective`, `generator_generates_quotient`, `Xchars_facts`;
   - `ap_eq_zero_of_dvd`, `ap_eq_LFunction`;
   - uniqueness theorems;
   - `spacing`;
   - the algebraic core of `gap_of_*` (polynomial mod `p` divisible by `Φ_{p^{j−1}}`).
2. **Analytic §1**: `integrableOn_modSym`, `birch`, `fourier`.
3. **§2 elementary**: `height_packing`, `tame_rank_le_two`, `tail`, `lattice_count`.
4. **§6 assembly**, taking the lemmas as hypotheses. This checks the quantifier bookkeeping early.
5. **External analytic inputs**: Rankin–Selberg, Deligne (weight 2), `afe`, `line_bound`, `mix`, `individual`, then Lemmas 2–4.
6. **Hardest external inputs**: Assing, Blomer–Michel (Lemma 1); MTT/Pollack existence; `exists_denominator`.

## 4. Principal difficulties

* **Modularity, and the integrality constant `D`** (`exists_denominator`). `D` requires the modular parametrization `X₀(N) → E`, which is not available. Possible shortcut: Manin–Drinfeld applied to the newform alone gives `[x] ∈ Ω' ℚ` for the period `Ω'` of `f`. The comparison `Ω'/Ω ∈ ℚ^×` still needs `E` and the optimal-curve/isogeny relation.
* **Existence of the `p`-adic series.** MTT needs the distribution relations of modular symbols, which come from the Hecke eigen-relation `a_p[x] = Σ_b[(x+b)/p] + [px]`. Pollack's signed series needs the `±`-decomposition of an order-1/2 distribution. TC has Amice transforms of admissible distributions, but not the Vishik / Amice–Vélu extension theorem.
* **Deep analytic estimates cited from the literature**: [As, Prop A.1] with `θ = 7/64` (Kim–Sarnak), and [BM, Cor 3.1]. Formalizing either is a major project in itself.
* **Rankin–Selberg asymptotic.** TC has the unfolding/residue identity. The Tauberian step to `Σ_{n≤x}|λ_f(n)|² ≍ x` is missing.
* **Deligne's bound** for the newform's coefficients at all `n`, including bad primes and prime powers. For weight 2 attached to `E`, it follows from Hasse (TC) via `IsNewformOf` and multiplicativity, but only at almost all primes. At the finitely many exceptional primes TC's bad-prime results apply.

## 5. Mathematical assessment of the manuscript (audit notes)

Elementary steps I checked in detail, and found correct:
- (gap) from interpolation, via `Φ_{p^{j−1}} ≡ (X−1)^{φ(p^{j−1})}` modulo `p` and the periodicity of quotient coefficients;
- (spacing);
- the consistency of (birch) and (fourier) (Parseval);
- the orthogonality formula `𝔼_χχ(u) = (p·1_{Δ mod q} − 1_{Δ mod q/p})/(p−1)`;
- the Hölder step in Lemma 2;
- the exponent arithmetic in Lemma 1 (`−1/2 + 2θ + 2/50 < −1/5`) and in §6 (`β < 2s' − 2/3`; `s < 7/18 ⇔ (3s−1)/2 < 1/12`; `4(s − 1/12) > 1 ⇔ s > 1/3`);
- the packing argument (coset counting modulo `m`-th powers, with Northcott's lower bound `c` for positive heights in bounded degree).

Points requiring expert verification before Phase 2 (I have **not** established them false):
1. Applicability of [As, Prop A.1] with shift divisor `q`, coefficients `b, |a| ≤ q^{1/50}` and lengths `U ≍ q`, including the handling of nonunit pairs. Also the uniformity in `a, b` of the exponent `(HU)^{1/2+θ+ε}` and of the factor `(1 + R/(q|ab|))^{1/2}`.
2. Applicability of [BM, Cor 3.1] to `Σ|λ_f(n₁)λ_f(n₂)|` over a lattice coset with determinant `q d₁d₂`, with the saving `(log q)^{−1/9}`. The exponent `1/9` should be compared with the true mean of `|λ_f|`, `(log x)^{−(1−8/3π)}` per variable.
3. Lemma 1 "Starting the argument", first case: the passage to `q* = p^{j*}` must preserve (scale) and the parity. It does, with `j* ≈ j/2`, but the constants must be tracked.
4. The (individual) bound: uniform boundedness of smooth dyadic blocks `Σ (a_n/n)W(n/U)e(nt)` via `sup y|f(t+iy)| < ∞`, after removing multiples of `p`. This is plausible and classical in form.
5. Lemma 4, plane case: "No column vanishes; three proportional columns would give a solution supported on one coordinate of size `≤ 2Z² < q`". This requires the solutions in (sol) to have all `n_i ≥ 1`. It does.

## 6. Lemma 4 (`lemma4_up4`): the formal proof

Status: proved in `Solution.lean` (namespaces `Up4A`–`Up4D`), resting exactly on `individual`
and `line_bound`. The formal proof follows the manuscript. Besides those two targets it uses proved ones (`lemma3_span`, `lattice_count`, `tame_rank_le_two`, `height_packing`,
`delta_reduction_bijective`). Two deviations from the written proof, neither changing a statement:

* **Pointwise coefficient bound.** The manuscript uses Ramanujan, `|λ_f(n)| ≤ d(n)`, which neither
  library provides. `line_bound` with `a = b = n`, `H = H' = 1` gives `|λ_f(n)|² ≪ d(n)⁴`, i.e.
  `|λ_f(n)| ≪ d(n)²`. Every use survives with `d(n)²` in place of `d(n)`, at the cost of a larger
  power of `log Z` in the plane case (`Σ_{n≤x} d(n)⁸ ≤ x(1+log x)^{255}`, TC
  `card_divisors_pow_le_zeta_pow`, `sum_Ioc_zeta_pow_le_mul_one_add_log_pow`). This is absorbed by
  taking `B = 2000` instead of `B = 200` (the manuscript's `B` is an internal choice).
* **Line case without the case split on `P`.** On a line, solutions are `l·u` with `u` primitive;
  `n ↦ gcd(n)` is injective there, `n_i ≥ gcd(n)` and `n_1 > Y/2`, so
  `∏|c_{n_i}| ≪ ∏ n_i^{-3/8} ≤ gcd(n)^{-9/8} (Y/2)^{-3/8}` and the sum is `≪ Y^{-3/8}`.
* **No separate dimension-four step.** Three independent solutions already give the minor vector `b`
  of the dimension-three argument, so tuples with span of dimension `≥ 3` are all counted there.

Steps (namespaces `Up4A`, `Up4B`, `Up4C`, then the assembly):

* **A. Expansion.** `c_n = λ_f(n) n^{-1/2} (w(n/Z) − w(n/Y))` is real (`F.conj = F`), vanishes for
  `n ≤ Y/2`, and `|c_n| ≤ |λ_f(n)| n^{-1/2}`. `T_Z − T_Y = Σ_{η∈Δ} F_η` is real, so
  `J = Σ_{η ∈ Δ⁴} t(η)` with `t(η) = q⁻¹ Σ_a ∏_k F_{η_k}(a) = Σ_{n ∈ Sol(η)} ∏_k c_{n_k}`,
  `Sol(η) = {n ∈ idx⁴ : Σ η_k n_k ≡ 0 (q)}`. AM–GM and (individual) give `|t(η)| ≤ K := C(log Z)²`.
* **B. Close pairs.** `η, η'` are close if `η'/η` has a representative of height `≤ p^B` modulo
  `Q`. Each `η` has `≤ N₀ = C(1 + B log p)²` close partners (`tame_rank_le_two`, `height_packing`).
  For two distinct position pairs, `≤ (p−1)² N₀²` tuples satisfy both. With
  `Γ = q⁻¹Σ_a G(a) S(a)²`, `G = Σ_{close (η,η')} F_η F_η'` (the same for each of the six pairs, by
  symmetry), `|Σ_{¬NC} t − 6Γ| ≤ 15 (p−1)² N₀² K` (pointwise `m − 1_{m≥1} ≤ m(m−1)/2`), and
  `6|Γ| ≤ 36 q⁻¹Σ|G|² + J/4`, `q⁻¹Σ|G|² ≤ ((p−1)N₀)² K`. Hence
  `J ≤ (4/3)(|Σ_{NC} t| + 51 (p−1)² N₀² K)`.
* **C. Tuples with no close pair**, by the rational span `W` of `Sol(η)`:
  * `dim W ≥ 3`: three independent solutions give the minor vector `b ≠ 0`, `|b_i| ≤ 6Z³`,
    `b_i η_l ≡ b_l η_i (q)`; the shared lemma `ratio_rep` (cancel the common `p`-power) gives
    representatives of `η_l/η_1` of height `≤ 6Z³` modulo `Q`, so at most `(p−1) R₀³` tuples.
  * `dim W ≤ 2`, split `t(η)` into dyadic boxes `2^{k_i} ≤ n_i < 2^{k_i+1}`. A box whose solutions
    below `2^{k_i+1}` are pairwise proportional costs `≪ Y^{-3/8}` (line case).
  * Otherwise `dim W = 2`. `L' = ⟨Sol(η)⟩` projects injectively to a coordinate pair with nonzero
    minor; `LatAux` gives a basis `u, w` of the image with `det(u, w) = index`, lifted to `r₁, r₂`.
    Columns `v_k = (r₁_k, r₂_k)`, `D_il = det(v_i, v_l)`, `Σ η_k D_kl ≡ 0 (q)`. No column vanishes,
    no three are proportional.
    * Good plane (some partition `{il, mr}` with `D_il D_mr ≠ 0` and `max > p^B`): per box,
      `lattice_count` (second assertion) and two Cauchy–Schwarz steps give
      `≪ p^{-B/4}(1 + log 2Z)^{255}`.
    * Bad plane: with no close pair all six `D_il` are nonzero and `≤ p^B` (else `ratio_rep` makes
      a pair close), and `η_3/η_1, η_4/η_1` satisfy the relation of Lemma 3 with `x = η_2/η_1`;
      at most `(p−1)² (C p^{ε/2})²` tuples.
* **D. Assembly.** `J ≤ C((p−1)R₀³ + p^{2+ε} + p²N₀²) K + p⁴ (2 log Z)⁴ (C Y^{-3/8} + C p^{-500}(1+log 2Z)^{255})`.

## 7. Lemma 3 (`lemma3_span`): the formal proof

Status: **proved** in `Solution.lean` (namespaces `L3A`–`L3D`), axiom-clean. It uses only proved
targets (`height_packing`, `delta_reduction_bijective`, and `tame_rank_le_two` through `card_RB_le`).
The plan below was carried out as written; no statement changed. Constants: `B' = ⌈B⌉`,
`k = ⌈2/ε⌉ + 1`, `m = ⌊j/2k⌋`, `E = ⌊j/4kG⌋` with `G = k(9 + 6B') + 6k + 3(1 + 3k + 2kB')`.
Every size is bounded by an explicit power of `p` (`HP_le`, `hbig_le`). Main lemmas:
`L3A.abs_det_le_prod_colsum`, `L3A.res_key_real` (resultant step), `L3A.exists_factor`,
`L3C.height_root`, `L3C.height_beta`, `L3R.rank_le_two`, `L3R.beta_ne_zero`, `L3R.beta_inj`,
`L3R.card_le_packing`, `L3B.eq_of_prod_eq` (`P ≠ 0`), `L3B.dichotomy`, `L3B.classes`, `L3D.core`.


The formal proof follows the manuscript's structure (classes by the direction of `(a, b)`, the
dichotomy on `k`-fold products, the rank bound, height packing) but replaces the `p`-adic root
`α ∈ ℚ̄_p` and the product formula by integer polynomials and resultants. No statement changes.

* **Classes.** Each `z` in the set gets a triple `(a, b, d)`. A maximal subset `S` of pairwise
  non-proportional directions `(a, b)` exists; every `z` is proportional to some `s ∈ S`, and then
  `t' d z ≡ t d' s (q)` (with `t, t'` the first nonzero coordinate), so `ratio_rep` puts `z/s` in
  `RB(2B)`. Hence `#set ≤ |S| · |RB(2B)|`, and `|RB(2B)| ≪ (1 + log p)²` (`card_RB_le`).
* **Dichotomy** with `k > 2/ε`. If the map from `k`-multisets of `S` to products in `Δ` is
  injective, `|S|^k / k! ≤ (|S| + k - 1 choose k) ≤ p - 1`. Otherwise two multisets `I ≠ J` with
  equal products give `P = ∏_I ℓ_z ∏_J d_z − ∏_J ℓ_z ∏_I d_z ∈ ℤ[X]` (`ℓ_z = a_z + b_z X`), with
  `P(x₀) ≡ 0 (q)`, `deg P ≤ k`, `‖P‖₁ ≤ 2^{k+1} p^{2Bk}`; `P ≠ 0` because the root multiplicity of
  `P` at `−a_z/b_z` counts `z` in `I` and in `J` (the `ℓ_z` are pairwise non-proportional).
* **The factor.** In the factorization of `P` in `ℤ[X]` some nonconstant irreducible factor `F` has
  `p^m ∣ F(x₀)` with `m ≥ (j − log_p ‖P‖₁)/k`. Mignotte's bound through Mathlib's Mahler measure
  gives `|coeff F| ≤ 2^k ‖P‖₁`.
* **The number field.** `K = ℚ[X]/(F)`, `θ` the root, `β_z = (a_z + b_z θ)/d_z`. Heights:
  `h(θ) ≤ log M(F_θ) ≤ log M(P) ≤ log ‖P‖₁` (Tau Ceti `primitiveMinpoly_dvd_iff`,
  `log_mahlerMeasure_eq_mul_absLogHeight₁`), hence `h(β_z) ≪ log p`.
* **Resultant step** (replaces the product formula). If `U ∈ ℤ[X]` has `p^m ∣ U(x₀)`, `deg U ≤ n`,
  `|coeff U| ≤ H_U` and `p^m > ((n+1)H_U)^{deg F} ((deg F + 1)|coeff F|)^n`, then `F ∣ U` in
  `ℚ[X]`: otherwise `Res(F, U) ≠ 0`, `Res = F A + U B` in `ℤ[X]` gives `p^m ∣ Res`, and the column
  bound on the Sylvester determinant gives `|Res| < p^m`.
* **Rank.** For three `β`'s, exponents in `{0..⌊cj⌋}³` collide in `Δ` (`(cj)³ > p`), and the
  resultant step turns the collision into a multiplicative relation in `K`. So `mulRank ≤ 2`, the
  `β_z` are nonzero and distinct (else `p ∣ d_z z` or `z ≡ z' (p)`), and `height_packing` gives
  `|S| ≪ (1 + log p)²`.
* **Assembly.** `#set ≤ max((k! p)^{1/k}, C(1 + log p)²) · C(1 + log p)² ≪ p^ε`.

## 8. (individual): the formal proof

Status: **proved** in `Solution.lean` (namespaces `IndA`–`IndD`), axiom-clean, using no other
target. It needs neither Ramanujan nor Rankin–Selberg: the mean square `Σ_{n<X}|a_n|² ≪ X²` is
Mathlib's `CuspFormClass.exists_sum_range_norm_sq_qExpansion_coeff_le_of_mem_strictPeriods`.

* **Smooth blocks** (`IndB.block_bound`, `IndB.block_bound_p`). The manuscript writes the block
  as an integral of `f(t + v/U + i/U)` against the Fourier transform of `x⁻¹W(x)e^{2πx}`. The
  formal proof uses instead the Fourier coefficients on the line `Im z = 1/U`
  (`qExpansion_coeff_eq_intervalIntegral`): the block equals `∫₀¹ f(u + i/U) P(t − u) du` for a
  trigonometric polynomial `P`, and `‖f‖ ≤ C U` there (`CuspFormClass.exists_bound`). The bound
  `∫₀¹|P| ≪ 1/U` comes from second differences: `|P(v)| |1 − e(v)|² ≤ Σ|Δ²c|` and
  `|1 − e(v)| ≥ 4 min(v, 1 − v)`. Multiples of `p` are removed by averaging over `t + l/p`, as in
  the manuscript.
* **Fourth moment** (`IndC.fourth_pieces`, `IndD.moment_bound`). The weights are split along the
  ladder `U_l = min(2^l Y, Z)`; `G² = Σ_l P_l(P_l + 2Σ_{l'<l} P_{l'})`, the `l`-th term has
  frequencies in `(2^{l-1}Y, 2^{l+2}Y)`, terms three apart are orthogonal modulo `q` (all
  frequencies are below `4Z < q`), and discrete Parseval bounds each term. The average over `a` is
  taken over residues directly; no passage to `∫ dt` is needed.

## 9. (mix): proof

`mix` is proved in `Solution.lean` from `afe`, `line_bound` and the deferred Rankin–Selberg input
`rankinSelberg_lower`. It has three parts.

* **(U) upper bound** (`MixU.upper`): for weights of modulus `≤ 1` on indices in `[V₁, V₂]`
  with `V₂⁸ ≤ p^{j-1}`, `𝔼_χ|Σ λ(n)n^{-1/2}ω_n χ(n)|² ≪ 1 + log(V₂/V₁)`. Orthogonality
  (`FourierAux.sum_Xchars`), grouping of pairs by the reduced ratio, `line_bound` on each line and
  `tail` (with `L = 1`) over the ratios. With `V₁ = 1`, `V₂ = U` this is `𝔼_χ|P_U|² ≪ log U`.
* **(M) mixed moment** (`MixG.mixed`): `afe` at `C = q^{3/2}`.
  - Dual term (`MixF.termB`): the Kloosterman bound `|K(c; p^j)| ≤ 2 p^{⌈j/2⌉}` (stationary
    phase by `x ↦ x(1 + p^{⌈j/2⌉} z)`) gives `|𝔼_χ χ(u) τ(χ)²/q| ≤ 2p/Q`; the dual series is
    summed with the pointwise bound `|λ(l)| ≪ l^{1/8}` (from `line_bound` with `a = b = l` and the
    divisor bound) up to `T₁ ≈ X log X`, `X = N q^{1/2}`, and by its exponential decay beyond.
  - Main term minus `P_U` (`MixF.termA`, `MixE.main_partial`): `l ≤ U/2` costs `O(U/C · log U)`
    by the pair sums; `U/2 < l ≤ Y₀` costs `O(1)` by the pair sums and `tail`; `l > Y₀` costs
    `o(1)` by summing over the `p - 1` residue classes with the pointwise bound. This replaces
    the manuscript's rectangle counting by residue classes; no lattice count is needed.
  - The asymptotics (`MixG.t1`–`t5`, `tB`, `ev_scale`) use only `log q ≥ c₁ p^s`, `β < s`:
    `p`, `U`, `log q` and every fixed constant are at most `q^{1/200}` for large `p`.
* **(L) lower bound** (`MixL.lowerL`), the amplifier of the manuscript.
  - `Amp.amp S = ∏_{ℓ ∈ S} (1 - λ(ℓ)X_ℓ + ψ(ℓ)X_ℓ²)` as an arithmetic function, with `ψ` the
    nebentypus of the newform (`dirichletLift`). `Amp.amp_mul_lam`: `amp_S * λ = λ · 1_{(n,S)=1}`,
    from Tau Ceti's multiplicativity and prime-power recurrence at every prime (bad primes
    included). The manuscript writes `1_{ℓ ∤ N}` for `ψ(ℓ)`; the formal amplifier uses `ψ(ℓ)`,
    which is correct for any nebentypus and needs no argument that `ψ` is trivial.
  - `MixL.amp_identity`: `A(χ)P_U(χ) = P°(χ) + R(χ)` with `P°` the sum over `m ≤ U/2` coprime to
    the primes `≤ L` and `p`, and `R` a combination of the shifted sums over `U/(2d) < n ≤ U`.
  - `𝔼|P°|² ≤ 2B²𝔼|P_U|² + 2𝔼|R|²` (`B = Σ_d |a_d| d^{-1/2}`), and `𝔼|R|² = O_L(1)` by (U) on
    `[U/(2d), U]`.
  - `MixL.ms_lower`: `𝔼|P°|² ≥` diagonal `-` off-diagonal; the off-diagonal pairs have reduced
    ratios with `ab > L` (`MixL.pair_bound_L`), so `tail` with this `L` bounds them by
    `O(L^{-1/4} log U)`.
  - Diagonal: `MixL.factor_all` removes the primes `≤ L` and `p` at the cost of
    `∏ (1 + K₂/ℓ) ≤ 2 (2 log L)^{K₂}` (`MixL.local_bound` from `|λ(n)| ≪ d(n)²`, and Tau Ceti's
    `sum_primesLE_one_div_le_log_log_add_log_two`). Then `rankinSelberg_lower` gives
    `≫ (log L)^{-K₂} log U`.
  - `L` is fixed so that `(log L)^{K₂}` loses to `L^{1/4}` (`isLittleO_log_rpow_rpow_atTop`),
    and `p` is then taken large. The manuscript's sharper constant `(log 2L)^{-4}` (from
    `|λ(ℓ)| ≤ 2`) is not needed.

## 10. Lemma 1: proof

`lemma1_amplify` and `lemma1_admissible` are proved in `Solution.lean` from `afe`, `line_bound`,
`tail`, `lattice_count`, `deligne_bound` and the cited `assing_shifted`, `blomerMichel_sieve`.

* **Assembly** (`L1A.amplify_of`): `M(q) ≤ 4 𝔼_χ |A(√N q, χ)|²` from `afe` (the dual sum is
  conjugate up to a unimodular factor). The smooth partition `ψ(n/V) + Σ_k Φ(n/V(4/3)^k) + tail`
  with `V = q/p^41` splits `A` into a short part (`n ≤ (4/3) V ≤ q/p^40`), `K ≪ log p` long blocks
  with `q/p^41 ≤ U ≤ 2 q p²`, and an exponentially small tail.
* **Short blocks** (`SB.short_bound`): orthogonality over `G/Δ`, then pairs `n ≡ ηm`. Pairs with
  reduced ratio `ab ≤ Q^{1/4}` are summed by (line) and (tail) (`MixU.pair_bound_small`). The
  others are grouped by dyadic rectangle and `η`: either the rectangle contains two independent
  solutions (the second assertion of `lattice_count`, injective projections, the fourth moment
  `Σ_{n ≤ x} d(n)⁴ ≤ x(1 + log x)^{15}`), or all its solutions lie on one line through the origin
  with `ab > Q^{1/4}` (then (line) and the divisor bound). The `(p - 1)(K + 1)²` pieces cost `O(1)`
  under (scale) (`SB.extra_le`).
* **Long blocks, (amplify)** (`LB.long_bound`): insert `m⁻¹ Σ_{ξ ∈ 𝒜} χ(ξ) = 1` and enlarge to
  all characters mod `q` (`LB.amp_expand`, gain `p` from `φ(q)/|𝒳|`). For each pair `(ξ, ξ')` an
  integer representative `A/B` of `ξ'/ξ` with `|A|, B ≤ q^{1/50}` (`LB.rep_pair`) turns the
  congruence into `q ∣ Bn - An'`. The line `Bn = An'` costs `LT(A, B)` (`LB.line_eta`), and the
  line terms over `ξ'` are bounded by (tail) because distinct `ξ'` give distinct reduced ratios
  (`LB.line_sum`). The off-line pairs, with nonunits allowed, are Assing's sums over dyadic shift
  ranges and the three sign cases (`LB.offline_bound`); after normalisation they are
  `≤ C p^{47 + 2A} q^{-1/5}` (`LB.off_asymp`), negligible since `log q ≥ c₁ p^s`
  (`LB.ev_power`). The pairs divisible by `p` cost `≤ C e^{-2c₀U/q}(1 + U/q)/p`
  (`LB.nonunit_bound`, `LB.msq_p`). Result: `𝔼_χ|B_U|² ≤ C(p/m + 1)` for each long block.
* **9/10 admissible** (`AD.admissible_910`): take `j₀ = 2⌈p^{9/10}/log p⌉ + e`. A ratio `η ∈ Δ`
  is *bad* if `x ≡ ηy (mod q)` has a nonzero solution with `max(|x|, |y|) < q^{1/400}`.
  - At most `p^{1/3}` bad ratios (`AD.admiss_case2`): enlarge to `G/Δ` (`amp_expand` with
    `𝒜 = Δ`). For good `η` the Blomer–Michel bound gives `|C*_η| ≪ e^{-2c₀U/q} (U/q)(log q)^{-1/9}`
    (`AD.good_sum`, `AD.bm_asymp`), for bad `η` Cauchy–Schwarz gives
    `≪ e^{-2c₀U/q}(1 + U/q)` (`AD.bad_sum`); `AD.block2` is the per-block bound. The blocks are
    combined with the weights `1/(K + 1) + min(u_k, 1/u_k)`, `u_k = (U_k/q)^{1/2}`
    (`AD.ms_split_w`, `AD.geo_min`), so that the term `p (log q)^{-1/9}` loses no power of
    `log p`: `M(q) ≪ log q + p^{1/3}(1 + log p)² + p(log q)^{-1/9} ≪ log q`.
  - More than `p^{1/3}` bad ratios: a short vector of a bad lattice gives, after removing the gcd
    of its coordinates, a representative of `η` of height `< q^{1/400}` modulo `p^{j_*}`
    (`AD.vec_rep`), where `j_* ∈ {⌈p^{9/10}/log p⌉ - 1, ⌈p^{9/10}/log p⌉}` has parity `e`.
    Reduction `Δ_{j₀} → Δ_{j_*}` is injective, so (amplify) at `j_*` with `m > p^{1/3}` gives
    `M(p^{j_*}) ≪ log p^{j_*}`.

Differences from the written proof (no statement changed):
* The long-block bound is `C(p/m + 1)` per block (the `+ 1` absorbs the nonunit pairs); summed
  over the `K ≪ log p` blocks this gives (amplify) with `(1 + log p)²`.
* In the manuscript the bad lattices of Case 1 are compared at level `j_*` "of the same parity
  at most `j/2`"; here `j_*` is chosen near `j₀/2` directly, with the same effect.
* The weighted Cauchy–Schwarz over blocks makes explicit the manuscript's
  "`Σ_U e^{-cU/q}√(U/q) ≪ 1`".

