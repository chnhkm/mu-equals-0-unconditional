# Correspondence: manuscript ↔ `Challenge.lean`

Manuscript: *Vanishing of cyclotomic analytic μ-invariants at large primes*.
All Lean names live in namespace `MuZero` (file `Challenge.lean`). Line numbers refer to the
Phase 1 version of `Challenge.lean`. "TC" means Tau Ceti and "ML" means Mathlib.

## 0. Global conventions and standing hypotheses

| Manuscript | Lean |
|---|---|
| fixed elliptic curve `E/ℚ` | `E : WeierstrassCurve ℚ` with `[E.IsElliptic]`; any Weierstrass equation (not necessarily minimal). Every derived object (`period`, `ap`, `IsGoodPrime`) is computed from minimal models, so it is invariant under change of equation. |
| `f`, the normalized weight-two newform of `E` (level `N`) | `F : HeckeRing.GL2.Newform M 2` with `hF : E.IsNewformOf F` (TC). `IsNewformOf` requires trivial nebentypus and `a_ℓ(F) = a_ℓ(E)` for almost all primes `ℓ`. By TC `IsNewformOf.level_eq_and_coe_eq`, such an `F` is unique (level and function). **Implicit assumption: the modularity theorem.** Without it no such `F` may exist. Every statement is universally quantified over `F`, so modularity is needed only for non-vacuity, never as a hypothesis of a proof (see MissingMath §A1). The level `M` of `F` plays the role of the conductor `N`. That `M` equals the conductor is not used and not stated. |
| "sufficiently large", "`≪`", "`≍`", "constants depend on `E` and fixed real parameters" | Explicit quantifiers. For every choice of the fixed parameters (`s, β, c₁, c₂, B, ε, w`, …) there exist `C` (or `c > 0`) and `P₀` such that the bound holds for all primes `p ≥ P₀` and all `j` in the stated range. Constants never depend on `p`, `j`, `q`, `χ`, `a`. |
| (scale) `log q ≍ p^s`, `1/3 < s < 1` | `InScale s c₁ c₂ p j : c₁ p^s ≤ log(p^j) ≤ c₂ p^s`, with `0 < c₁ ≤ c₂` arbitrary and fixed. |
| "the chosen sequence" of counterexample primes | It is not a single object: (a) the lemmas are stated for all large primes (they do not use exceptionality), (b) exceptionality enters only through `GapProperty` (Lemma 2 hypothesis) and through `gap_of_ordinary` / `gap_of_signed`, (c) admissibility is relative to an arbitrary set `P` of primes and a parity `e` (`IsAdmissible F P e s`). |

## 1. Definitions (§1)

| Lean | Line | Manuscript | Notes |
|---|---|---|---|
| `instNeZeroPow` | 36 | — | Bookkeeping: `p^j ≠ 0` for prime `p`, so that `ZMod (p^j)` is finite. It carries no mathematical assumption (it is proved). |
| `period E` | 42 | `Ω`: least positive real period of a Néron differential | `E.neronLattice.leastPositiveRealPeriod` (TC `WeierstrassCurve.neronLattice`: the period lattice of the reduced global minimal model; `Submodule.leastPositiveRealPeriod := sInf {x > 0 real, x ∈ Λ}`). Positivity: TC `leastPositiveRealPeriod_neronLattice_pos`. Exact match. |
| `ap E p` | 47 | `a_p = p + 1 − #Ẽ(𝔽_p)` | Frobenius trace of the reduction of `(E/ℚ_p).minimal ℤ_p` (ML `WeierstrassCurve.minimal`, `reduction`; TC `frobeniusTrace = #𝔽+1−pointCount`, with `pointCount` counting projective points). Exact match at good primes. At bad primes it is the standard `a_p ∈ {0, ±1}` (TC `HasAdditiveReduction.frobeniusTrace_reduction_eq_zero`, …), which the manuscript never uses. The link to ML `WeierstrassCurve.LFunction` is `ap_eq_LFunction`. |
| `IsGoodPrime E p` | 51 | good prime | TC `HasGoodReductionAt` (good reduction of the minimal model over `ℤ_p`). |
| `coeffF F n` | 55 | `a_n`, the coefficients of `f = Σ a_n e(nz)` | `(qExpansion 1 F).coeff n` (ML/TC). |
| `modSym E F x` | 60 | `[x] = Ω⁻¹ Re ∫_{i∞}^x 2πi f(z) dz` | Path `z = x+it`, `t: ∞ → 0`, `dz = i dt`, so `∫_{i∞}^x 2πi f dz = 2π∫_0^∞ f(x+it) dt`. Lean: `(2π ∫_{Ioi 0} f(ofComplex(x+tI)) dt).re / Ω`. The integral is a Bochner integral; integrability is the theorem `integrableOn_modSym`, so the junk value 0 cannot silently occur. |
| `modSymRat E F x` | 67 | `[x]` as a rational number | `[x]` itself when rational (no choice involved: `ℚ → ℝ` is injective), otherwise 0. Rationality is `modSymRat_cast`. It is used only to feed `S(a)` into `ℚ`-algebras (the `p`-adic side). |
| `Delta p j` | 74 | `Δ = {η ∈ G : η^{p−1} = 1}`, `G = (ℤ/qℤ)ˣ` | Kernel of `η ↦ η^{p−1}`. Exact. |
| `Xchars p j` | 78 | `𝒳`: primitive characters mod `q` trivial on `Δ`, extended by zero | `DirichletCharacter ℂ (p^j)` (ML; `MulChar` vanishes on nonunits), `IsPrimitive` (ML), trivial on `Δ`. Exact. |
| `S E F p j a` | 83 | `S(a) = Σ_{η∈Δ}[ηa/q]` | `[ (ηa mod q).val / q ]`. `[x]` depends only on `x mod 1` because `f` is 1-periodic, so the choice of representative is irrelevant. |
| `Ssym sym p j a` | 89 | the same sum for a `ℚ`-valued symbol | Used with `sym = modSymRat E F`. |
| `tau χ` | 95 | `τ(χ) = Σ_a χ(a) e_q(a)` | ML `gaussSum χ ZMod.stdAddChar`, where `stdAddChar a = e(a/q)`. Exact. |
| `twistedL F χ` | 102 | `L(E, χ, 1)`, the central value of the twist with coefficients `a_n χ(n)` | `ModularForm.L 2 (CuspForm.twist χ F) 1`. TC `CuspForm.twist` (level `Mq²`) has `n`-th coefficient `χ(n)a_n` (`qExpansion_twist_coeff`). ML `ModularForm.L` is the entire continuation (Mellin transform, `CuspForm.differentiable_L`) and equals `Σ χ(n)a_n n^{−s}` for `Re s > 2` (`CuspForm.hasSum_L`, width 1 for Γ₁). This is the standard analytic continuation, evaluated at `s = 1` (the centre for weight 2). |
| `secondMoment F p j` | 109 | `M(q) = 𝔼_χ |L(E,χ,1)|²` | Average over `𝒳`. Exact. |
| `avgG` | 113 | `𝔼_a` over `G`; normalized norms | `‖g‖₁ = avgG |g|`, `‖g‖₂² = avgG g²`. |
| `redUnits p j` | 117 | reduction modulo `q/p` | `(ℤ/p^j)ˣ → (ℤ/p^{j−1})ˣ`. |
| `Scirc` | 121 | `S°`: `S` minus its average on each fiber modulo `q/p` | Exact. |
| `GapProperty E F D p j` | 128 | (gap) | `∀ a a'` in one fiber, `∃ n ∈ ℤ, D(S(a)−S(a')) = pn`. Exact. |
| `IsTopGenerator p γ` | 136 | "a topological generator of `1+pℤ_p`" | `γ ∈ unitsPrincipal p 1` (TC, this is `1+pℤ_p`) and the closure of `⟨γ⟩` is everything. Exact. |
| `genPoly sym p γ j` | 141 | "a polynomial in ζ of degree `< p^{j−1}` with coefficients `S(a)` in generator order" | `Σ_{k<p^{j−1}} S(γ^k mod q) X^k ∈ ℚ[X]`. By `generator_generates_quotient`, `{γ^k}` runs once through `G/Δ`, so `genPoly(ζ) = Σ_{aΔ} S(a) χ(a)` for the character with `χ(γ) = ζ`. |
| `evalDisc p L z` | 146 | `L(T)` at `T = ζ − 1` | `Σ' n, coeff_n(L) z^n` in `ℂ_p` (ML `PadicComplex`). It converges for `‖z‖ < 1` and bounded coefficients. The manuscript's "fixed embedding of algebraic numbers into `\bar ℚ_p`" is replaced by working directly with the `p`-power roots of unity of `ℂ_p`. The two formulations are equivalent because `genPoly` has rational coefficients, so every complex character `χ ∈ 𝒳` corresponds, through any embedding, to exactly one primitive `ζ ∈ ℂ_p` of order `p^{j−1}`, and conversely. |
| `unitRoot p a` | 151 | `α`, the unit root of `X² − a_p X + p` | Defined by `dite`/`choose`. Existence and uniqueness for `p ∤ a` are `unitRoot_spec` (Hensel), so the definition is canonical. |
| `IsOrdinaryInterpolant` | 157 | "the common value in (birch) is the series evaluated at `T=ζ−1` times … the `j`th power of the unit root" [Be (24)] | `∀ j ≥ 2, ∀ ζ` primitive of order `p^{j−1}`: `genPoly(ζ) = α^j L(ζ−1)`. **Normalization check:** with the MTT measure `μ(a+p^nℤ_p) = α^{−n}[a/p^n] − α^{−n−1}[a/p^{n−1}]` and `χ` primitive of conductor `p^j`, the second term sums to zero, so `∫χ dμ = α^{−j} Σ_a χ(a)[a/q]`. This is exactly the identity above, and it matches the manuscript's "integral factor = α^j". Only `j ≥ 2` is imposed. These conditions already determine `L` (`ordinaryInterpolant_unique`), and the MTT series satisfies them, so the definition agrees with the MTT series once both exist. |
| `IsSignedInterpolant` | 168 | Pollack's `L_p^±` [Po], interpolation as in [KK §3.1.4]: "up to sign, `Π_{1≤i<j−1, i≡j (2)} Φ_{p^i}(ζ)`" | `genPoly(ζ) = (−1)^{⌈j/2⌉} Π Φ_{p^i}(ζ) · L^±(ζ−1)` for `j ≥ 2` with `j ≡ e (mod 2)` (`e=0`: plus/even `j`; `e=1`: minus/odd `j`). **Discrepancy (explicit choice of sign):** the manuscript writes "up to sign". The Lean sign is derived from Pollack's normalization `L_p(f,α) = L^+ log^+ + α L^- log^-`, `log^± = p^{−1}Π_{n≥1} Φ_{p^{2n} / p^{2n−1}}(1+T)/p`, `α² = −p`. At `ζ` of order `p^{j−1}` this gives `log^+(ζ−1) = p^{−j/2}Π_{even i<j−1}Φ_{p^i}(ζ)` (`j` even, `log^−` vanishes) and `log^−(ζ−1) = p^{−(j+1)/2}Π_{odd i<j−1}Φ_{p^i}(ζ)` (`j` odd, `log^+` vanishes). Hence `Σ S χ = α^j L_p(α)(ζ−1) = (α²/p)^{⌈j/2⌉}ΠΦ·L^± = (−1)^{⌈j/2⌉}ΠΦ·L^±`. The sign is the same for both choices of `α`. **Review item R1**: the sign must be right, otherwise no interpolant exists, `signedPAdicL = 0`, and the main theorem becomes false. |
| `ordinaryPAdicL E F p γ` | 179 | `L_p(E)` | The unique interpolant if one exists (`dite`/`choose`), else `0`. Canonical by `ordinaryInterpolant_unique`. Existence for large `p` is `exists_ordinaryInterpolant`. |
| `signedPAdicL E F p e γ` | 184 | `L_p^+(E)` (`e=0`), `L_p^-(E)` (`e=1`) | As above (`signedInterpolant_unique`, `exists_signedInterpolant`). |
| `MuVanishes p L` | 189 | "vanishing of its μ-invariant means that some coefficient is a `p`-adic unit" | Literal. It is equivalent to TC `PowerSeries.muInvariant L = 0` (TC `muInvariant_eq_zero_iff`). |

## 2. Theorems of §1

| Lean | Line | Manuscript | Correspondence and issues |
|---|---|---|---|
| `main_theorem` | 197 | **Theorem** | `∃ P₀, ∀ p ≥ P₀` prime, good, `∀ γ` topological generator: `p ∤ a_p ⇒ μ(L_p)=0`, and `a_p = 0 ⇒ μ(L_p^+) = μ(L_p^-) = 0`. Hypotheses: `E` elliptic and `F` attached to `E` (the paper's `f`). **The quantification over all `γ` is stronger than "for a chosen `γ`"** but equivalent to it: μ = 0 does not depend on `γ`, because a change of generator is the automorphism `T ↦ (1+T)^u − 1` of `ℤ_p⟦T⟧`. The statement does not assume that the series exist; existence is part of what has to be proved, since if no interpolant exists the series is `0` and `MuVanishes` fails. The manuscript writes "`p ∣ a_p`, when `a_p=0` by Hasse"; Lean uses the hypothesis `a_p = 0`, which is equivalent for `p ≥ 5` (`ap_eq_zero_of_dvd`). |
| `integrableOn_modSym` | 209 | implicit (`[x]` well defined) | The integrand is integrable on `(0,∞)`. This rests on cusp-form decay at `∞` and at the cusp `x`. |
| `exists_denominator` | 217 | "Fix a positive integer `D` with `D[x] ∈ ℤ`" | It rests on the modular parametrization, Manin–Drinfeld and the periods of `E`. **Implicitly uses that `f` comes from `E` via a modular parametrization (the modularity theorem in its strong form, with the Manin constant).** Only the existence of some `D` is claimed. See MissingMath §A2. |
| `modSymRat_cast` | 223 | implicit | Corollary of `exists_denominator`. |
| `ap_eq_zero_of_dvd` | 229 | "`a_p=0` by Hasse's bound" | `p ≥ 5`, good, `p ∣ a_p ⇒ a_p = 0`. Uses TC `abs_frobeniusTrace_le_two_mul_sqrt_card`. |
| `ap_eq_LFunction` | 234 | implicit | `a_p` (point count) equals ML's `L`-function coefficient at good `p`. It connects `ap` with `IsNewformOf`. |
| `unitRoot_spec` | 239 | implicit (existence of `α`) | Hensel's lemma (ML `hensels_lemma`). |
| `ordinaryInterpolant_unique`, `signedInterpolant_unique` | 245, 252 | implicit (the series is well defined) | Weierstrass preparation (ML `exists_isWeierstrassFactorization`): a nonzero `L ∈ ℤ_p⟦T⟧` has finitely many zeros in the open disc. The hypotheses `p ∤ a` (so `α` is a unit, nonzero) and `e < 2` are needed. Uniqueness holds for every `sym : ℚ → ℚ`. |
| `exists_ordinaryInterpolant` | 260 | "The series are then integral by the ordinary measure construction" | Mazur–Tate–Teitelbaum: for large good ordinary `p ∤ D`, an interpolant exists in `ℤ_p⟦T⟧`. Hypotheses `p ∤ D` and the `D`-integrality are those of the manuscript ("Exclude `p ∣ D`"). |
| `exists_signedInterpolant` | 270 | "… and [Po, Remark 5.5, Thm 5.6]" | Pollack: for large good `p ∤ D` with `a_p = 0`, signed interpolants exist in `ℤ_p⟦T⟧`. **This depends on review item R1 (the sign).** |
| `delta_reduction_bijective` | 279 | "Reduction identifies `Δ` with its counterpart at any lower positive exponent" | `BijOn` of the reduction map `Δ_{p^j} → Δ_{p^i}`, `1 ≤ i ≤ j`. |
| `generator_generates_quotient` | 285 | "The image of the chosen generator generates the cyclic group `G/Δ` of order `p^{j−1}`" | For `p` odd. Exact. |
| `Xchars_facts` | 294 | "They are even and have order `p^{j−1}`"; "`|𝒳| = p^{j−2}(p−1)` and `τ(χ)τ(χ̄) = q`" | For `p` odd, `j ≥ 2`. `orderOf χ` is the order in the group of Dirichlet characters. |
| `birch` | 302 | (birch) | `Σ_{aΔ∈G/Δ} S(a)χ(a)` is written as `(p−1)⁻¹Σ_{a∈G}S(a)χ(a)`. The two are equal since `S` is `Δ`-invariant, `χ` is trivial on `Δ`, and `|Δ| = p−1` for `j ≥ 1`. I checked the normalization against the standard derivation (Gauss identity plus Mellin at `s=1`, evenness of `χ`, real coefficients of `f`). |
| `gap_of_ordinary`, `gap_of_signed` | 311, 323 | derivation of (gap): "Thus the left side … lies in `pℤ_p[ζ]` … for every `j` of the chosen parity" | Hypotheses: an interpolant exists, `μ(L) ≠ 0` (no unit coefficient), `p ≥ 5`, good, ordinary or `a_p=0`. Conclusion: `GapProperty E F D p j` for every `j ≥ 2` (of parity `e` in the signed case). `p ∤ D` is not assumed and is not needed: the argument works with `D·S ∈ ℤ` directly. The manuscript's "Use every even `j` for the ordinary or plus series" also allows odd `j` in the ordinary case, and the Lean statement covers all `j ≥ 2` there. |
| `spacing` | 334 | (spacing) | Under (gap): `‖S°‖₁ ≤ (2D/p)‖S°‖₂²`. Purely combinatorial. |
| `fourier` | 342 | (fourier) | The three identities. I checked them for mutual consistency: Parseval applied to the first identity gives the second. |

## 3. §2 definitions and claims

| Lean | Line | Manuscript | Notes |
|---|---|---|---|
| `InScale` | 358 | (scale) | see §0 |
| `ratHeight r` | 362 | height `max(|a|, b)` of `a/b` reduced, `b>0` | Uses `Rat.num`, `Rat.den` (reduced). It equals ML `Height.mulHeight₁` on `ℚ` (`Rat.mulHeight₁_eq_max`). |
| `IsTame p i r` | 365 | "tame modulo `Q`" (`Q = p^i`) | `p ∤ ab` and `a ≡ ηb (mod Q)` for some `η ∈ Δ_Q`. Exact. |
| `HasRepOfHeight p i ξ H` | 371 | "has a rational representative of height `≤ H` modulo `p^i`" | Exact. |
| `mulRank S` | 377 | multiplicative rank (rank modulo torsion of the generated group) | `finrank_ℤ` of the `ℤ`-span of `S ∖ {0}` in `Additive Kˣ`. `Module.finrank` over `ℤ` ignores torsion. **Caveat:** for infinitely generated groups `finrank` is the junk value `0`. Every set used is finite (`height_packing`: a finset; `tame_rank_le_two`: finitely many fractions of bounded height), so the caveat does not apply. |
| `height_packing` | 383 | "A finite set … of rank at most `r` and `h ≤ L` has size `O_r((1+L)^r)` for fixed degree bound" | `∀ d r, ∃ C, ∀ K` number field (in `Type`) of degree `≤ d`, … Uses `NumberField.absLogHeight₁` (ML, absolute logarithmic height). |
| `tame_rank_le_two` | 391 | "For fixed `B>0` the tame fractions of height `≤ p^B` have rank at most two" | Modulo `Q = p^i`, where "`log Q ≍ log q`" is made explicit as `c₃ j ≤ i ≤ c₄ j`, under (scale). |
| `tail` | 400 | (tail) | Over reduced positive fractions `a/b` (coprime pairs `(a,b)`), tame modulo `Q = p^i`, with `L < ab ≤ Q^{1/4}`. The sum runs over pairs in `[1,Q]²`, which contains all of them. |
| `lam F n` | 413 | `λ_f(n) = a_n/√n` | Exact. |
| `line_bound` | 417 | (line) | `l` ranges over the integers in `[H, H']`. |
| `shortestLength`, `rectCount` | 426, 430 | shortest length `l`, lattice count in a rectangle | For sublattices of finite index of `ℤ²` (the only lattices used: congruence lattices). |
| `lattice_count` | 436 | the planar lattice count paragraph (both assertions) | "Its count is `O(U₁U₂/D₀)`" is read as the count in any translate of the `U₁×U₂` rectangle. This reading is what the applications in §3–§5 use. |

## 4. §3

| Lean | Line | Manuscript | Notes |
|---|---|---|---|
| `IsAdmissible F P e s` | 450 | "Call `s` admissible if at every sufficiently large prime of the sequence one can choose `j` of the fixed parity satisfying (scale) and `M(q) ≪ log q`, with constants uniform along the sequence" | Relative to an arbitrary set `P` of primes and a parity `e`. The constants `c₁, c₂, C, P₀` are existentially quantified once, so they are uniform along `P`. |
| `lemma1_amplify` | 458 | Lemma 1, (amplify) | `𝒜 ⊆ Δ` nonempty, with every `ξ ∈ 𝒜` having a representative of height `≤ q^{1/100}`, gives `M(q) ≤ C(log q + (p/|𝒜|)(1+log p)²)`. **Context made explicit:** (scale) is assumed, because the proof uses `p = q^{o(1)}` ("`U = q^{1+o(1)}`", "negligible by (scale)"). |
| `lemma1_admissible` | 470 | Lemma 1, "Moreover, 9/10 is admissible" | For every set of primes and parity. The proof does not use exceptionality, so this is the natural reading. |
| `Asum` | 476 | `A(C,χ) = Σ a_nχ(n)n⁻¹e^{−2πn/C}` | `tsum` (absolutely convergent). |
| `afe` | 483 | (afe) | **Weakened identification of the root number:** Lean asserts `∃ w ∈ {±1}`, independent of `χ` and `C`, instead of naming `w_E`. Naming it would require fixing a sign convention between TC `Newform.frickeSign` and the root number. The paper only needs `|w| = 1` and independence from `χ`. Restricted to `(q, N) = 1` (`N` = level `M`), which is the standard range of validity and always the case for large `p`. **Review item R2.** |

## 5. §4

| Lean | Line | Manuscript | Notes |
|---|---|---|---|
| `IsCutoff w` | 494 | "smooth `w` on `[0,∞)`, valued in `[0,1]`, `=1` up to `1/2`, `=0` from 1 on" | `ContDiff ℝ ∞ w` on all of `ℝ`, with the conditions for `x ≥ 0`. This is no restriction: such a `w` on `[0,∞)` extends smoothly by `1` to `x < 0`. All lemmas are stated for every such `w`, with constants allowed to depend on `w`. |
| `Zpar`, `Ypar` | 499, 502 | `Z = exp(p^β)`, `Y = exp(p^{β/2})` | Exact. |
| `idx p U` | 505 | "sum over positive indices" with `p ∤ n` and `w(n/U) ≠ 0` | `1 ≤ n ≤ ⌊U⌋`, `p ∤ n`. Since `w(x) = 0` for `x ≥ 1`, this contains the support. |
| `PU`, `TU` | 508, 513 | `P_U(χ)`, `T_U(a)` | Exact, as finite sums. |
| `fourthMoment` | 519 | `J = q⁻¹Σ_{a mod q}|T_Z(a) − T_Y(a)|⁴` | Over all residues. Exact. |
| `mix` | 525 | (mix) | For `U ∈ {Y, Z}`, under (scale) and `0 < β < s`. |
| `lemma2_lower` | 538 | Lemma 2 | Hypotheses made explicit: (scale), `M(q) ≤ C₀ log q` ("Fix an admissible `s` and the corresponding `q`"), (gap) with the integer `D` of `exists_denominator`. Conclusion: `J ≥ c p³(log Z)⁴/(log q)³`. `Q` is not used in the statement. |

## 6. §5

| Lean | Line | Manuscript | Notes |
|---|---|---|---|
| `lemma3_span` | 554 | Lemma 3 | Under (scale). This context is implicit in the manuscript: the proof uses §2 and `j³/p → ∞`. The count is over `z ∈ Δ` (mod `q`). |
| `R0` | 566 | `R₀` | `Q = p^{⌊j/2⌋}`. Exact. |
| `individual` | 572 | (individual) | For each `η ∈ Δ`, the `η`-summand of `T_Z − T_Y`. |
| `lemma4_up4` | 584 | Lemma 4 | Under (scale), `0 < β < s`. |

## 7. §6

The proof of the Theorem (infimum descent) is not stated as separate declarations. Its intermediate
inequalities are internal to the proof, and it is the proof of `main_theorem`. Blueprint.md lists
its steps and how they use the lemmas above.

## 8. Discrepancies and unresolved issues (summary)

* **R1** Sign in `IsSignedInterpolant` (manuscript: "up to sign"). The derivation above has to be checked against [Po]/[KK].
* **R2** `afe` names no explicit root number (`∃ w = ±1`).
* **R3** Modularity: the attached newform is a hypothesis object (`F`, `hF`). Non-vacuity needs the modularity theorem. `exists_denominator` needs, in addition, the modular parametrization of `E` by `X₀(N)` (Manin–Drinfeld, Néron differential pull-back).
* **R4** Quantifier structure: `main_theorem` is for all generators `γ` (stronger, equivalent). Lemmas are for all large primes (stronger than "along the sequence"). Admissibility is for an arbitrary set of primes. These are deliberate and documented strengthenings of the lemmas' scope. Each is either equivalent or follows from the manuscript's own proofs, which never use exceptionality outside (gap).
* **R5** The level of `F` is used as `N` (conductor). Equality with the conductor is not formalized (TC has `algorithmicConductor`, but no link to the level).

## Cited inputs stated in `Solution.lean` (not challenge targets)

| Lean name | Source | Statement | Notes |
|---|---|---|---|
| `MuZero.deligne_bound` | Deligne | `‖lam F n‖ ≤ d(n)` for `n ≥ 1` | weight-2 newform |
| `MuZero.twist_fricke` | Iwaniec–Kowalski Prop. 14.20 | Fricke transformation of the primitive twist | sign conventions checked numerically (11a, mod 7) |
| `MuZero.rankinSelberg_lower` | Rankin–Selberg | `Σ_{n≤x} |λ_F(n)|²/n ≥ c log x` | proved (`RS.rs_lower`), axiom-clean |
| `MuZero.assing_shifted` | Assing, Forum Math. 38 (2026), Prop. A.1 | shifted convolution bound, `θ = 7/64` | special case `f = g = F`, `M₁ = M₂`, `P₁ = P₂`, `G = W₁ ⊗ W₂`; printed typos in support and derivative bound read as intended |
| `MuZero.blomerMichel_sieve` | Blomer–Michel, J. Anal. Math. 151 (2023), Cor. 3.1 | `Σ_{S, (n₁n₂,q)=1} |λλ| ≪ X/(log z)^{1/9} + X^{1+ε}/z^{1/4} + X^ε Y z³`, `z = X^γ` | `f₁ = f₂ = F`; `C_q(X,Y)` with explicit `A₀`; Ramanujan (3.4) as a hypothesis |

