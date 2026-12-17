import Solution
open MuZero
open UpperHalfPlane HeckeRing.GL2 Complex Polynomial
open scoped Classical ComplexConjugate

namespace MuZero.Up4A

variable {M : ℕ} [NeZero M] (F : Newform M 2) (w : ℝ → ℝ) (p j : ℕ) [hpf : Fact p.Prime] (β : ℝ)

/-- the coefficient `c_n = λ_f(n) n^{-1/2} (w(n/Z) − w(n/Y))` -/
noncomputable def cc (n : ℕ) : ℂ :=
  lam F n / Real.sqrt n * (w (n / Zpar p β) - w (n / Ypar p β))

/-- the summand `F_η(a)` of `T_Z − T_Y` with frequency multiplier `η` -/
noncomputable def Fe (η : (ZMod (p ^ j))ˣ) (a : ZMod (p ^ j)) : ℂ :=
  ∑ n ∈ idx p (Zpar p β), cc F w p β n *
    ZMod.stdAddChar (a * (η : ZMod (p ^ j)) * (n : ZMod (p ^ j)))

/-- `Δ` as a finset -/
noncomputable def Ds : Finset (ZMod (p ^ j))ˣ := (Delta p j : Set (ZMod (p ^ j))ˣ).toFinset

/-- the tuple average `t(η) = q⁻¹ Σ_a ∏_k F_{η_k}(a)` -/
noncomputable def tt (η : Fin 4 → (ZMod (p ^ j))ˣ) : ℂ :=
  (∑ a : ZMod (p ^ j), ∏ k, Fe F w p j β (η k) a) / (p ^ j : ℂ)

lemma Ypar_le_Zpar (hβ : 0 < β) : Ypar p β ≤ Zpar p β := by
  unfold Ypar Zpar
  apply Real.exp_le_exp.mpr
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpf.out.one_lt.le) (by linarith)

lemma Ypar_pos : 0 < Ypar p β := Real.exp_pos _

/-- `T_Z − T_Y = Σ_{η ∈ Δ} F_η` -/
lemma TU_sub_eq (hβ : 0 < β) (hw : IsCutoff w) (a : ZMod (p ^ j)) :
    TU F w p j (Zpar p β) a - TU F w p j (Ypar p β) a = ∑ η ∈ Ds p j, Fe F w p j β η a := by
  unfold TU
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun η _ => ?_
  have hsub : idx p (Ypar p β) ⊆ idx p (Zpar p β) := by
    intro n hn
    simp only [idx, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    exact ⟨⟨hn.1.1, hn.1.2.trans (Nat.floor_le_floor (Ypar_le_Zpar p β hβ))⟩, hn.2⟩
  rw [Finset.sum_subset hsub (f := fun n => lam F n / Real.sqrt n * w (n / Ypar p β) *
    ZMod.stdAddChar (a * (η : ZMod (p ^ j)) * (n : ZMod (p ^ j)))) ?_]
  · rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [cc]; push_cast; ring
  · intro n hnZ hnY
    have hnY' : Ypar p β < n := by
      simp only [idx, Finset.mem_filter, Finset.mem_Icc, not_and, not_le] at hnY hnZ
      by_contra h
      push Not at h
      exact absurd (hnY (⟨hnZ.1.1, Nat.le_floor h⟩)) (not_not.mpr hnZ.2)
    have : w (n / Ypar p β) = 0 :=
      hw.2.2.2 _ ((one_le_div (Ypar_pos p β)).mpr hnY'.le)
    simp [this]

/-- the coefficients of an attached newform are real -/
lemma coeffF_conj {E : WeierstrassCurve ℚ} (hF : E.IsNewformOf F) (n : ℕ) :
    conj (coeffF F n) = coeffF F n := by
  have h := F.qExpansion_coeff_conj n
  rw [F.conj_eq_self_of_χ_eq_one hF.1] at h
  exact h.symm

lemma cc_conj {E : WeierstrassCurve ℚ} (hF : E.IsNewformOf F) (n : ℕ) :
    conj (cc F w p β n) = cc F w p β n := by
  simp only [cc, lam, map_mul, map_div₀, map_sub, Complex.conj_ofReal, coeffF_conj F hF]

lemma Fe_conj {E : WeierstrassCurve ℚ} (hF : E.IsNewformOf F) (η : (ZMod (p ^ j))ˣ)
    (a : ZMod (p ^ j)) : conj (Fe F w p j β η a) = Fe F w p j β (-η) a := by
  simp only [Fe, map_sum, map_mul, cc_conj F w p β hF]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Lemma2Aux.conj_stdAddChar, Units.val_neg]
  congr 2
  ring

lemma neg_mem_Ds (hp2 : p ≠ 2) {η : (ZMod (p ^ j))ˣ} (h : η ∈ Ds p j) : -η ∈ Ds p j := by
  simp only [Ds, Set.mem_toFinset, SetLike.mem_coe] at h ⊢
  exact DescentAux.neg_mem_Delta' hp2 h

/-- `T_Z − T_Y` is real -/
lemma S_conj {E : WeierstrassCurve ℚ} (hF : E.IsNewformOf F) (hp2 : p ≠ 2) (a : ZMod (p ^ j)) :
    conj (∑ η ∈ Ds p j, Fe F w p j β η a) = ∑ η ∈ Ds p j, Fe F w p j β η a := by
  rw [map_sum]
  simp_rw [Fe_conj F w p j β hF]
  exact Finset.sum_nbij' (fun η => -η) (fun η => -η) (fun η hη => neg_mem_Ds p j hp2 hη)
    (fun η hη => neg_mem_Ds p j hp2 hη) (fun η _ => neg_neg η) (fun η _ => neg_neg η)
    (fun η _ => rfl)

lemma norm_pow_four_of_conj {z : ℂ} (h : conj z = z) : ((‖z‖ : ℝ) : ℂ) ^ 4 = z ^ 4 := by
  have hz : ((z.re : ℝ) : ℂ) = z := Complex.conj_eq_iff_re.mp h
  rw [← hz, Complex.norm_real, Real.norm_eq_abs]
  rw [show ((|z.re| : ℝ) : ℂ) ^ 4 = (((|z.re| ^ 4 : ℝ)) : ℂ) by push_cast; ring,
    show (|z.re| ^ 4 : ℝ) = z.re ^ 4 from (Even.pow_abs ⟨2, rfl⟩ _)]
  push_cast; ring

lemma addChar_sum {N : ℕ} {ι : Type*} (ψ : AddChar (ZMod N) ℂ) (s : Finset ι) (f : ι → ZMod N) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, AddChar.map_add_eq_mul, ih, Finset.prod_insert hi]

/-- **(A3)** `J = Σ_{η ∈ Δ⁴} t(η)` -/
lemma fourthMoment_eq {E : WeierstrassCurve ℚ} (hF : E.IsNewformOf F) (hp2 : p ≠ 2) (hβ : 0 < β)
    (hw : IsCutoff w) :
    (fourthMoment F w p j β : ℂ) = ∑ η ∈ Fintype.piFinset (fun _ : Fin 4 => Ds p j), tt F w p j β η := by
  unfold fourthMoment tt
  push_cast
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [TU_sub_eq F w p j β hβ hw a, norm_pow_four_of_conj (S_conj F w p j β hF hp2 a)]
  rw [show (∑ η ∈ Ds p j, Fe F w p j β η a) ^ 4 = ∏ _k : Fin 4, ∑ η ∈ Ds p j, Fe F w p j β η a by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]]
  rw [Finset.prod_univ_sum]

/-- **(A4)** orthogonality: `t(η) = Σ_{n ∈ idx⁴, Σ η_k n_k ≡ 0} ∏ c_{n_k}` -/
lemma tt_eq (η : Fin 4 → (ZMod (p ^ j))ˣ) :
    tt F w p j β η = ∑ n ∈ Fintype.piFinset (fun _ : Fin 4 => idx p (Zpar p β)),
      (∏ k, cc F w p β (n k)) *
        (if ∑ k, (η k : ZMod (p ^ j)) * (n k : ZMod (p ^ j)) = 0 then 1 else 0) := by
  unfold tt Fe
  simp_rw [Finset.prod_univ_sum]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun n _ => ?_
  have e : ∀ a : ZMod (p ^ j), ∏ k, cc F w p β (n k) *
      ZMod.stdAddChar (a * (η k : ZMod (p ^ j)) * (n k : ZMod (p ^ j))) =
      (∏ k, cc F w p β (n k)) *
        ZMod.stdAddChar (a * ∑ k, (η k : ZMod (p ^ j)) * (n k : ZMod (p ^ j))) := by
    intro a
    rw [Finset.prod_mul_distrib, Finset.mul_sum, addChar_sum]
    simp_rw [mul_assoc]
  simp_rw [e]
  rw [← Finset.mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _)]
  have hq : ((p ^ j : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hpf.out.pos j).ne'
  split_ifs with h
  · rw [ZMod.card, mul_one]; push_cast
    exact mul_div_cancel_right₀ _ (pow_ne_zero _ (by exact_mod_cast hpf.out.ne_zero))
  · simp

lemma amgm4 (x : Fin 4 → ℝ) (hx : ∀ k, 0 ≤ x k) : ∏ k, x k ≤ (∑ k, x k ^ 4) / 4 := by
  simp only [Fin.prod_univ_four, Fin.sum_univ_four]
  have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
  have e1 : x 0 * x 1 ≤ (x 0 ^ 2 + x 1 ^ 2) / 2 := by nlinarith [sq_nonneg (x 0 - x 1)]
  have e2 : x 2 * x 3 ≤ (x 2 ^ 2 + x 3 ^ 2) / 2 := by nlinarith [sq_nonneg (x 2 - x 3)]
  have e3 : x 0 * x 1 * x 2 * x 3 ≤ ((x 0 * x 1) ^ 2 + (x 2 * x 3) ^ 2) / 2 := by
    nlinarith [sq_nonneg (x 0 * x 1 - x 2 * x 3)]
  have e4 : (x 0 * x 1) ^ 2 ≤ (x 0 ^ 4 + x 1 ^ 4) / 2 := by nlinarith [sq_nonneg (x 0 ^ 2 - x 1 ^ 2)]
  have e5 : (x 2 * x 3) ^ 2 ≤ (x 2 ^ 4 + x 3 ^ 4) / 2 := by nlinarith [sq_nonneg (x 2 ^ 2 - x 3 ^ 2)]
  linarith

/-- **(A5)** `|t(η)| ≤ ¼ Σ_k q⁻¹ Σ_a |F_{η_k}(a)|⁴` -/
lemma norm_tt_le (η : Fin 4 → (ZMod (p ^ j))ˣ) :
    ‖tt F w p j β η‖ ≤
      (∑ k, (∑ a : ZMod (p ^ j), ‖Fe F w p j β (η k) a‖ ^ 4) / (p ^ j : ℝ)) / 4 := by
  have hq : (0 : ℝ) < (p : ℝ) ^ j := pow_pos (by exact_mod_cast hpf.out.pos) j
  unfold tt
  rw [norm_div, show ‖((p : ℂ) ^ j)‖ = (p : ℝ) ^ j by
    rw [norm_pow, Complex.norm_natCast]]
  rw [div_le_iff₀ hq]
  calc ‖∑ a : ZMod (p ^ j), ∏ k, Fe F w p j β (η k) a‖
      ≤ ∑ a : ZMod (p ^ j), ∏ k, ‖Fe F w p j β (η k) a‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp_rw [norm_prod]
    _ ≤ ∑ a : ZMod (p ^ j), (∑ k, ‖Fe F w p j β (η k) a‖ ^ 4) / 4 :=
        Finset.sum_le_sum fun a _ => amgm4 _ fun k => norm_nonneg _
    _ = (∑ k, (∑ a : ZMod (p ^ j), ‖Fe F w p j β (η k) a‖ ^ 4) / (p : ℝ) ^ j) / 4 *
          (p : ℝ) ^ j := by
        rw [← Finset.sum_div, Finset.sum_comm, ← Finset.sum_div]
        field_simp

lemma norm_cc_le (hw : IsCutoff w) (n : ℕ) : ‖cc F w p β n‖ ≤ ‖lam F n‖ / Real.sqrt n := by
  unfold cc
  rw [norm_mul, norm_div, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hZ := hw.2.1 (n / Zpar p β) (div_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
  have hY := hw.2.1 (n / Ypar p β) (div_nonneg (Nat.cast_nonneg _) (Ypar_pos p β).le)
  have : |w (n / Zpar p β) - w (n / Ypar p β)| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  calc ‖lam F n‖ / Real.sqrt n * |w (n / Zpar p β) - w (n / Ypar p β)|
      ≤ ‖lam F n‖ / Real.sqrt n * 1 := mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := mul_one _

lemma cc_eq_zero (hβ : 0 < β) (hw : IsCutoff w) (n : ℕ) (hn : (n : ℝ) ≤ Ypar p β / 2) :
    cc F w p β n = 0 := by
  have hY := Ypar_pos p β
  have hYZ := Ypar_le_Zpar p β hβ
  have h1 : w (n / Ypar p β) = 1 :=
    hw.2.2.1 _ (by positivity) (by rw [div_le_iff₀ hY]; linarith)
  have h2 : w (n / Zpar p β) = 1 :=
    hw.2.2.1 _ (div_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) (by
      rw [div_le_iff₀ (lt_of_lt_of_le hY hYZ)]; linarith)
  simp [cc, h1, h2]

/-- the pointwise bound `|λ_f(n)| ≤ C d(n)²`, from `line_bound` at `a = b = n`, `H = H' = 1` -/
lemma lam_bound {E : WeierstrassCurve ℚ} [E.IsElliptic] (hF : E.IsNewformOf F) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ n : ℕ, 1 ≤ n → ‖lam F n‖ ≤ C₁ * (n.divisors.card : ℝ) ^ 2 := by
  obtain ⟨C, hC⟩ := line_bound E F hF
  have key : ∀ n : ℕ, 1 ≤ n → ‖lam F n‖ ^ 2 ≤ C * (n.divisors.card : ℝ) ^ 4 := by
    intro n hn
    have h := hC n n hn hn 1 1 le_rfl le_rfl
    have hs : (Finset.Icc 1 ⌊(1 : ℝ)⌋₊).filter (fun l : ℕ => (1 : ℝ) ≤ (l : ℝ)) = {1} := by
      ext l; simp [Nat.floor_one]
      omega
    rw [hs, Finset.sum_singleton, mul_one, Nat.cast_one, div_one, norm_mul, div_one,
      Real.log_one, add_zero, mul_one] at h
    calc ‖lam F n‖ ^ 2 = ‖lam F n‖ * ‖lam F n‖ := sq _
      _ ≤ C * (n.divisors.card : ℝ) ^ 2 * (n.divisors.card : ℝ) ^ 2 := h
      _ = C * (n.divisors.card : ℝ) ^ 4 := by ring
  have hC0 : 0 ≤ C := by
    have := key 1 le_rfl
    simp at this
    nlinarith [norm_nonneg (lam F 1)]
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, fun n hn => ?_⟩
  have h := key n hn
  rw [show C * (n.divisors.card : ℝ) ^ 4 = (Real.sqrt C * (n.divisors.card : ℝ) ^ 2) ^ 2 by
    rw [mul_pow, Real.sq_sqrt hC0]; ring] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h

/-- **(A6)** `|t(η)| ≤ C (log Z)²` for `η ∈ Δ⁴`, given (individual) at `p, j` -/
lemma tt_le (C : ℝ) (hind : ∀ η ∈ Delta p j,
      (∑ a : ZMod (p ^ j), ‖∑ n ∈ idx p (Zpar p β),
          lam F n / Real.sqrt n * (w (n / Zpar p β) - w (n / Ypar p β)) *
            ZMod.stdAddChar (a * (η : ZMod (p ^ j)) * (n : ZMod (p ^ j)))‖ ^ 4) / (p ^ j : ℝ) ≤
        C * Real.log (Zpar p β) ^ 2)
    (η : Fin 4 → (ZMod (p ^ j))ˣ) (hη : ∀ k, η k ∈ Delta p j) :
    ‖tt F w p j β η‖ ≤ C * Real.log (Zpar p β) ^ 2 := by
  refine (norm_tt_le F w p j β η).trans ?_
  have h : ∀ k, (∑ a : ZMod (p ^ j), ‖Fe F w p j β (η k) a‖ ^ 4) / (p ^ j : ℝ) ≤
      C * Real.log (Zpar p β) ^ 2 := fun k => hind (η k) (hη k)
  calc (∑ k, (∑ a : ZMod (p ^ j), ‖Fe F w p j β (η k) a‖ ^ 4) / (p ^ j : ℝ)) / 4
      ≤ (∑ _k : Fin 4, C * Real.log (Zpar p β) ^ 2) / 4 :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ => h k) (by norm_num)
    _ = C * Real.log (Zpar p β) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring

end MuZero.Up4A

namespace MuZero.Up4B
open Up4A

variable (p j : ℕ) [hpf : Fact p.Prime] (B : ℝ)

/-- reduction from `q = p^j` to `Q = p^{⌊j/2⌋}` -/
noncomputable def red : (ZMod (p ^ j))ˣ →* (ZMod (p ^ (j / 2)))ˣ :=
  ZMod.unitsMap (pow_dvd_pow p (Nat.div_le_self j 2))

/-- one-sided closeness: `η'/η` has a representative of height `≤ p^B` modulo `Q` -/
def Cl1 (η η' : (ZMod (p ^ j))ˣ) : Prop :=
  HasRepOfHeight p (j / 2) (red p j (η' * η⁻¹)) ((p : ℝ) ^ B)

/-- closeness of two entries (symmetric) -/
def Cl (η η' : (ZMod (p ^ j))ˣ) : Prop := Cl1 p j B η η' ∨ Cl1 p j B η' η

lemma Cl_comm {η η' : (ZMod (p ^ j))ˣ} : Cl p j B η η' ↔ Cl p j B η' η := Or.comm

/-- the residues of `Δ` modulo `Q` with a representative of height `≤ p^B` -/
noncomputable def RB : Finset (ZMod (p ^ (j / 2)))ˣ :=
  Finset.univ.filter (fun ξ => ξ ∈ Delta p (j / 2) ∧ HasRepOfHeight p (j / 2) ξ ((p : ℝ) ^ B))

lemma red_injOn (hj : 2 ≤ j) : Set.InjOn (red p j) (Delta p j) :=
  (delta_reduction_bijective p (j / 2) j (by omega) (Nat.div_le_self j 2)).injOn

lemma red_mem (η : (ZMod (p ^ j))ˣ) (h : η ∈ Delta p j) : red p j η ∈ Delta p (j / 2) :=
  DescentAux.Delta_reduce (Nat.div_le_self j 2) h

/-- each entry has at most `2|RB|` close partners -/
lemma card_Cl_le (hj : 2 ≤ j) (η : (ZMod (p ^ j))ˣ) (hη : η ∈ Delta p j) :
    ((Ds p j).filter (fun η' => Cl p j B η η')).card ≤ 2 * (RB p j B).card := by
  have hsub : (Ds p j).filter (fun η' => Cl p j B η η') ⊆
      (Ds p j).filter (fun η' => Cl1 p j B η η') ∪ (Ds p j).filter (fun η' => Cl1 p j B η' η) := by
    intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    rcases h2 with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h1, h⟩)
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  have hΔ : ∀ η' ∈ Ds p j, η' ∈ Delta p j := fun η' h => by simpa [Ds] using h
  have h1 : ((Ds p j).filter (fun η' => Cl1 p j B η η')).card ≤ (RB p j B).card := by
    refine Finset.card_le_card_of_injOn (fun η' => red p j (η' * η⁻¹)) ?_ ?_
    · intro η' hη'
      obtain ⟨hD, hc⟩ := Finset.mem_filter.mp hη'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        red_mem p j _ (mul_mem (hΔ η' hD) (inv_mem hη)), hc⟩
    · intro a ha b hb hab
      have ha' := hΔ a (Finset.mem_filter.mp ha).1
      have hb' := hΔ b (Finset.mem_filter.mp hb).1
      have : red p j a = red p j b := by
        have := congrArg (· * red p j η) hab
        simpa [map_mul] using this
      exact red_injOn p j hj ha' hb' this
  have h2 : ((Ds p j).filter (fun η' => Cl1 p j B η' η)).card ≤ (RB p j B).card := by
    refine Finset.card_le_card_of_injOn (fun η' => red p j (η * η'⁻¹)) ?_ ?_
    · intro η' hη'
      obtain ⟨hD, hc⟩ := Finset.mem_filter.mp hη'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        red_mem p j _ (mul_mem hη (inv_mem (hΔ η' hD))), hc⟩
    · intro a ha b hb hab
      have ha' := hΔ a (Finset.mem_filter.mp ha).1
      have hb' := hΔ b (Finset.mem_filter.mp hb).1
      have : red p j a⁻¹ = red p j b⁻¹ := by
        have := congrArg (red p j η⁻¹ * ·) hab
        simpa [map_mul, ← mul_assoc] using this
      have := red_injOn p j hj (inv_mem ha') (inv_mem hb') this
      exact inv_injective this
  omega

/-- `|RB| ≪ (1 + B log p)²`: the representatives are tame of rank `≤ 2` (`tame_rank_le_two`),
so height packing applies -/
lemma card_RB_le (s c₁ c₂ : ℝ) (hs : 1 / 3 < s ∧ s < 1) (hc : 0 < c₁ ∧ c₁ ≤ c₂) (hB : 0 < B) :
    ∃ C : ℝ, ∃ P₀ : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime], P₀ ≤ p → ∀ j : ℕ, 2 ≤ j →
      InScale s c₁ c₂ p j → ((RB p j B).card : ℝ) ≤ C * (1 + B * Real.log p) ^ 2 := by
  obtain ⟨P₀, hrank⟩ := tame_rank_le_two s c₁ c₂ (1 / 3) (1 / 2) B hs hc ⟨by norm_num, by norm_num⟩ hB
  obtain ⟨Chp, hChp⟩ := height_packing 1 2
  refine ⟨Chp, P₀, fun p _ hp j hj hsc => ?_⟩
  set i := j / 2 with hidef
  have hi1 : (1 / 3 : ℝ) * j ≤ i := by
    have : j ≤ 3 * i := by omega
    have : (j : ℝ) ≤ 3 * i := by exact_mod_cast this
    linarith
  have hi2 : (i : ℝ) ≤ 1 / 2 * j := by
    have : 2 * i ≤ j := by omega
    have : (2 * i : ℝ) ≤ j := by exact_mod_cast this
    linarith
  have hr := hrank p hp j i hsc hi1 hi2
  have hrep : ∀ ξ ∈ RB p j B, ∃ r : ℚ, ratHeight r ≤ (p : ℝ) ^ B ∧ RankAux.Good p r ∧
      RankAux.Rep i r ξ := fun ξ hξ => by
    obtain ⟨r, h1, h2, h3, h4⟩ := (Finset.mem_filter.mp hξ).2.2
    exact ⟨r, h1, ⟨h2, h3⟩, h4⟩
  choose! r hrH hrG hrR using hrep
  set S := (RB p j B).image r
  have hinj : Set.InjOn r (RB p j B : Set (ZMod (p ^ i))ˣ) := by
    intro a ha b hb hab
    rw [Finset.mem_coe] at ha hb
    exact DescentAux.rep_unique (hrG a ha) (hrR a ha) (hab ▸ hrR b hb)
  have hcard : S.card = (RB p j B).card := Finset.card_image_of_injOn hinj
  have h0 : (0 : ℚ) ∉ S := by
    intro h
    obtain ⟨ξ, hξ, hr0⟩ := Finset.mem_image.mp h
    apply (hrG ξ hξ).1
    rw [hr0]; simp
  have hST : (S : Set ℚ) ⊆ {r : ℚ | IsTame p i r ∧ ratHeight r ≤ (p : ℝ) ^ B} := by
    intro x hx
    obtain ⟨ξ, hξ, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨⟨(hrG ξ hξ).1, (hrG ξ hξ).2, ξ, (Finset.mem_filter.mp hξ).2.1, hrR ξ hξ⟩, hrH ξ hξ⟩
  have hSr : mulRank (S : Set ℚ) ≤ 2 :=
    (TailAux.mulRank_mono hST ((TailAux.finite_height_le _).subset fun x hx => hx.2)).trans hr
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hL : 0 ≤ B * Real.log p := mul_nonneg hB.le (Real.log_nonneg hp1)
  have hpack := hChp ℚ (by simp) S h0 hSr (B * Real.log p) hL (fun x hx => by
    obtain ⟨ξ, hξ, rfl⟩ := Finset.mem_image.mp hx
    rw [TailAux.absLogHeight_rat]
    calc Real.log (ratHeight (r ξ)) ≤ Real.log ((p : ℝ) ^ B) :=
          Real.log_le_log (lt_of_lt_of_le one_pos (RankAux.one_le_ratHeight _)) (hrH ξ hξ)
      _ = B * Real.log p := by rw [Real.log_rpow (by linarith)])
  rwa [hcard] at hpack

/-- the tuples `Δ⁴` -/
noncomputable def T4 : Finset (Fin 4 → (ZMod (p ^ j))ˣ) := Fintype.piFinset (fun _ => Ds p j)

lemma sum_T4 {γ : Type*} [AddCommMonoid γ] (f : (Fin 4 → (ZMod (p ^ j))ˣ) → γ) :
    ∑ η ∈ T4 p j, f η = ∑ a ∈ Ds p j, ∑ b ∈ Ds p j, ∑ c ∈ Ds p j, ∑ d ∈ Ds p j, f ![a, b, c, d] := by
  rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_product']
  refine Finset.sum_nbij' (fun η => (((η 0, η 1), η 2), η 3)) (fun x => ![x.1.1.1, x.1.1.2, x.1.2, x.2])
    ?_ ?_ ?_ ?_ ?_
  · intro η hη
    have h := Fintype.mem_piFinset.mp hη
    simp only [Finset.mem_product]
    exact ⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩
  · intro x hx
    simp only [Finset.mem_product] at hx
    refine Fintype.mem_piFinset.mpr fun k => ?_
    fin_cases k
    · exact hx.1.1.1
    · exact hx.1.1.2
    · exact hx.1.2
    · exact hx.2
  · intro η _
    funext k; fin_cases k <;> rfl
  · intro x _; rfl
  · intro η _
    congr 1
    funext k; fin_cases k <;> rfl

lemma sum_T4_perm {γ : Type*} [AddCommMonoid γ] (σ : Equiv.Perm (Fin 4))
    (f : (Fin 4 → (ZMod (p ^ j))ˣ) → γ) :
    ∑ η ∈ T4 p j, f (η ∘ σ) = ∑ η ∈ T4 p j, f η := by
  refine Finset.sum_nbij' (fun η => η ∘ σ) (fun η => η ∘ σ.symm) ?_ ?_ ?_ ?_ ?_
  · intro η hη
    exact Fintype.mem_piFinset.mpr fun k => Fintype.mem_piFinset.mp hη (σ k)
  · intro η hη
    exact Fintype.mem_piFinset.mpr fun k => Fintype.mem_piFinset.mp hη (σ.symm k)
  · intro η _; funext k; simp
  · intro η _; funext k; simp
  · intro η _; rfl

lemma tt_perm {M : ℕ} [NeZero M] (F : Newform M 2) (w : ℝ → ℝ) (β : ℝ) (σ : Equiv.Perm (Fin 4))
    (η : Fin 4 → (ZMod (p ^ j))ˣ) : tt F w p j β (η ∘ σ) = tt F w p j β η := by
  unfold tt
  have h : ∀ a, ∏ k, Fe F w p j β ((η ∘ σ) k) a = ∏ k, Fe F w p j β (η k) a := fun a =>
    Equiv.prod_comp σ (fun k => Fe F w p j β (η k) a)
  simp_rw [h]

lemma card_Ds (hj : 1 ≤ j) : ((Ds p j).card : ℝ) = (p : ℝ) - 1 := by
  have h := FourierAux.card_Delta_finset (p := p) j hj
  have : (((Ds p j).card : ℝ) : ℂ) = (((p : ℝ) - 1 : ℝ) : ℂ) := by
    push_cast; exact h
  exact_mod_cast this

lemma sum_Cl_le (hj : 2 ≤ j) (a : (ZMod (p ^ j))ˣ) (ha : a ∈ Ds p j) :
    (∑ b ∈ Ds p j, if Cl p j B a b then (1 : ℝ) else 0) ≤ 2 * (RB p j B).card := by
  rw [Finset.sum_boole]
  have := card_Cl_le p j B hj a (by simpa [Ds] using ha)
  exact_mod_cast this

lemma sum_Cl_le' (hj : 2 ≤ j) :
    (∑ a ∈ Ds p j, ∑ b ∈ Ds p j, if Cl p j B a b then (1 : ℝ) else 0) ≤
      ((p : ℝ) - 1) * (2 * (RB p j B).card) := by
  calc (∑ a ∈ Ds p j, ∑ b ∈ Ds p j, if Cl p j B a b then (1 : ℝ) else 0)
      ≤ ∑ _a ∈ Ds p j, (2 * ((RB p j B).card : ℝ)) :=
        Finset.sum_le_sum fun a ha => sum_Cl_le p j B hj a ha
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, card_Ds p j (by omega)]

lemma card_filter_T4 (P : (Fin 4 → (ZMod (p ^ j))ˣ) → Prop) [DecidablePred P] :
    (((T4 p j).filter P).card : ℝ) = ∑ η ∈ T4 p j, if P η then (1 : ℝ) else 0 := by
  rw [Finset.sum_boole]

lemma count_pd (hj : 2 ≤ j) :
    (((T4 p j).filter (fun η => Cl p j B (η 0) (η 1) ∧ Cl p j B (η 2) (η 3))).card : ℝ) ≤
      ((p : ℝ) - 1) ^ 2 * (2 * (RB p j B).card) ^ 2 := by
  rw [card_filter_T4, sum_T4]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  have e : ∀ a b c d : (ZMod (p ^ j))ˣ, (if Cl p j B a b ∧ Cl p j B c d then (1 : ℝ) else 0) =
      (if Cl p j B a b then (1 : ℝ) else 0) * (if Cl p j B c d then (1 : ℝ) else 0) := by
    intro a b c d; split_ifs <;> simp_all
  simp_rw [e, ← Finset.mul_sum, ← Finset.sum_mul]
  have h := sum_Cl_le' p j B hj
  have h0 : 0 ≤ ∑ a ∈ Ds p j, ∑ b ∈ Ds p j, if Cl p j B a b then (1 : ℝ) else 0 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  calc _ ≤ (((p : ℝ) - 1) * (2 * (RB p j B).card)) * (((p : ℝ) - 1) * (2 * (RB p j B).card)) :=
        mul_le_mul h h h0 (le_trans h0 h)
    _ = _ := by ring

lemma count_ps (hj : 2 ≤ j) :
    (((T4 p j).filter (fun η => Cl p j B (η 0) (η 1) ∧ Cl p j B (η 0) (η 2))).card : ℝ) ≤
      ((p : ℝ) - 1) ^ 2 * (2 * (RB p j B).card) ^ 2 := by
  rw [card_filter_T4, sum_T4]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  have e : ∀ a b c : (ZMod (p ^ j))ˣ, (if Cl p j B a b ∧ Cl p j B a c then (1 : ℝ) else 0) =
      (if Cl p j B a b then (1 : ℝ) else 0) * (if Cl p j B a c then (1 : ℝ) else 0) := by
    intro a b c; split_ifs <;> simp_all
  simp_rw [e]
  have hR : (0 : ℝ) ≤ 2 * (RB p j B).card := by positivity
  calc (∑ a ∈ Ds p j, ∑ b ∈ Ds p j, ∑ c ∈ Ds p j, ∑ _d ∈ Ds p j,
        (if Cl p j B a b then (1 : ℝ) else 0) * (if Cl p j B a c then (1 : ℝ) else 0))
      = ∑ a ∈ Ds p j, ((∑ b ∈ Ds p j, if Cl p j B a b then (1 : ℝ) else 0) *
          (∑ c ∈ Ds p j, if Cl p j B a c then (1 : ℝ) else 0)) * ((p : ℝ) - 1) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul, card_Ds p j (by omega)]; ring
    _ ≤ ∑ _a ∈ Ds p j, ((2 * ((RB p j B).card : ℝ)) * (2 * (RB p j B).card)) * ((p : ℝ) - 1) := by
        refine Finset.sum_le_sum fun a ha => ?_
        have h1 := sum_Cl_le p j B hj a ha
        have h0 : 0 ≤ ∑ b ∈ Ds p j, if Cl p j B a b then (1 : ℝ) else 0 :=
          Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
        have hp1 : (0 : ℝ) ≤ (p : ℝ) - 1 := by
          have := (Fact.out : p.Prime).one_lt; have : (1 : ℝ) < p := by exact_mod_cast this
          linarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h1 h0 hR) hp1
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, card_Ds p j (by omega)]; ring

set_option maxSynthPendingDepth 3 in
lemma exists_perm : ∀ a b c d : Fin 4, a < b → c < d → (a ≠ c ∨ b ≠ d) →
    ∃ σ : Equiv.Perm (Fin 4), ((σ 0 = a ∧ σ 1 = b) ∨ (σ 0 = b ∧ σ 1 = a)) ∧
      (((σ 2 = c ∧ σ 3 = d) ∨ (σ 2 = d ∧ σ 3 = c)) ∨
        ((σ 0 = c ∧ σ 2 = d) ∨ (σ 0 = d ∧ σ 2 = c))) := by
  decide

/-- two distinct close-pair conditions: at most `(p-1)² (2|RB|)²` tuples -/
lemma count_two (hj : 2 ≤ j) (a b c d : Fin 4) (hab : a < b) (hcd : c < d) (hne : a ≠ c ∨ b ≠ d) :
    (((T4 p j).filter (fun η => Cl p j B (η a) (η b) ∧ Cl p j B (η c) (η d))).card : ℝ) ≤
      ((p : ℝ) - 1) ^ 2 * (2 * (RB p j B).card) ^ 2 := by
  obtain ⟨σ, h1, h2⟩ := exists_perm a b c d hab hcd hne
  have hc : ∀ x y : (ZMod (p ^ j))ˣ, Cl p j B x y ↔ Cl p j B y x := fun x y => Cl_comm p j B
  rw [card_filter_T4]
  rcases h2 with h2 | h2
  · have hiff : ∀ η : Fin 4 → (ZMod (p ^ j))ˣ, (Cl p j B (η a) (η b) ∧ Cl p j B (η c) (η d)) ↔
        (Cl p j B ((η ∘ σ) 0) ((η ∘ σ) 1) ∧ Cl p j B ((η ∘ σ) 2) ((η ∘ σ) 3)) := by
      intro η
      simp only [Function.comp_apply]
      rcases h1 with ⟨e0, e1⟩ | ⟨e0, e1⟩ <;> rcases h2 with ⟨e2, e3⟩ | ⟨e2, e3⟩ <;>
        simp only [e0, e1, e2, e3] <;>
        exact and_congr (by first | exact Iff.rfl | exact hc _ _) (by first | exact Iff.rfl | exact hc _ _)
    calc (∑ η ∈ T4 p j, if Cl p j B (η a) (η b) ∧ Cl p j B (η c) (η d) then (1 : ℝ) else 0)
        = ∑ η ∈ T4 p j, (if Cl p j B ((η ∘ σ) 0) ((η ∘ σ) 1) ∧ Cl p j B ((η ∘ σ) 2) ((η ∘ σ) 3)
            then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun η _ => by simp only [hiff η]
      _ = _ := sum_T4_perm p j σ (fun ζ : Fin 4 → (ZMod (p ^ j))ˣ =>
            if Cl p j B (ζ 0) (ζ 1) ∧ Cl p j B (ζ 2) (ζ 3) then (1 : ℝ) else 0)
      _ = _ := (card_filter_T4 p j _).symm
      _ ≤ _ := count_pd p j B hj
  · have hiff : ∀ η : Fin 4 → (ZMod (p ^ j))ˣ, (Cl p j B (η a) (η b) ∧ Cl p j B (η c) (η d)) ↔
        (Cl p j B ((η ∘ σ) 0) ((η ∘ σ) 1) ∧ Cl p j B ((η ∘ σ) 0) ((η ∘ σ) 2)) := by
      intro η
      simp only [Function.comp_apply]
      rcases h1 with ⟨e0, e1⟩ | ⟨e0, e1⟩ <;> rcases h2 with ⟨e2, e3⟩ | ⟨e2, e3⟩ <;>
        simp only [e0, e1, e2, e3] at * <;>
        first
        | exact and_congr (by first | exact Iff.rfl | exact hc _ _) (by first | exact Iff.rfl | exact hc _ _)
        | (subst_vars; exact and_congr (by first | exact Iff.rfl | exact hc _ _)
            (by first | exact Iff.rfl | exact hc _ _))
    calc (∑ η ∈ T4 p j, if Cl p j B (η a) (η b) ∧ Cl p j B (η c) (η d) then (1 : ℝ) else 0)
        = ∑ η ∈ T4 p j, (if Cl p j B ((η ∘ σ) 0) ((η ∘ σ) 1) ∧ Cl p j B ((η ∘ σ) 0) ((η ∘ σ) 2)
            then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun η _ => by simp only [hiff η]
      _ = _ := sum_T4_perm p j σ (fun ζ : Fin 4 → (ZMod (p ^ j))ˣ =>
            if Cl p j B (ζ 0) (ζ 1) ∧ Cl p j B (ζ 0) (ζ 2) then (1 : ℝ) else 0)
      _ = _ := (card_filter_T4 p j _).symm
      _ ≤ _ := count_ps p j B hj

lemma exists_perm01 : ∀ a b : Fin 4, a < b → ∃ σ : Equiv.Perm (Fin 4), σ 0 = a ∧ σ 1 = b := by
  decide

variable {M : ℕ} [NeZero M] (F : Newform M 2) (w : ℝ → ℝ) (β : ℝ)

/-- by symmetry every pair of positions gives the same close-pair sum -/
lemma sum_pair_eq (a b : Fin 4) (hab : a < b) :
    ∑ η ∈ T4 p j, (if Cl p j B (η a) (η b) then tt F w p j β η else 0) =
      ∑ η ∈ T4 p j, (if Cl p j B (η 0) (η 1) then tt F w p j β η else 0) := by
  obtain ⟨σ, e0, e1⟩ := exists_perm01 a b hab
  calc ∑ η ∈ T4 p j, (if Cl p j B (η a) (η b) then tt F w p j β η else 0)
      = ∑ η ∈ T4 p j, (if Cl p j B ((η ∘ σ) 0) ((η ∘ σ) 1) then tt F w p j β (η ∘ σ) else 0) := by
        refine Finset.sum_congr rfl fun η _ => ?_
        simp only [Function.comp_apply, e0, e1, tt_perm]
    _ = _ := sum_T4_perm p j σ (fun ζ => if Cl p j B (ζ 0) (ζ 1) then tt F w p j β ζ else 0)

/-- the close pairs of entries -/
noncomputable def CPs : Finset ((ZMod (p ^ j))ˣ × (ZMod (p ^ j))ˣ) :=
  (Ds p j ×ˢ Ds p j).filter (fun ab => Cl p j B ab.1 ab.2)

/-- `G(x) = Σ_{close (a,b)} F_a(x) F_b(x)` -/
noncomputable def Gc (x : ZMod (p ^ j)) : ℂ :=
  ∑ ab ∈ CPs p j B, Fe F w p j β ab.1 x * Fe F w p j β ab.2 x

/-- **(B-Γ)** the close-pair sum is `q⁻¹ Σ_x G(x) S(x)²` -/
lemma sum_pair01 :
    ∑ η ∈ T4 p j, (if Cl p j B (η 0) (η 1) then tt F w p j β η else 0) =
      (∑ x : ZMod (p ^ j), Gc p j B F w β x * (∑ c ∈ Ds p j, Fe F w p j β c x) ^ 2) /
        (p ^ j : ℂ) := by
  have h1 : ∀ η : Fin 4 → (ZMod (p ^ j))ˣ, (if Cl p j B (η 0) (η 1) then tt F w p j β η else 0) =
      (∑ x : ZMod (p ^ j), if Cl p j B (η 0) (η 1) then ∏ k, Fe F w p j β (η k) x else 0) /
        (p ^ j : ℂ) := by
    intro η; unfold tt; split_ifs <;> simp
  simp_rw [h1]
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sum_T4]
  simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  have hG : Gc p j B F w β x = ∑ a ∈ Ds p j, ∑ b ∈ Ds p j,
      if Cl p j B a b then Fe F w p j β a x * Fe F w p j β b x else 0 := by
    unfold Gc CPs; rw [Finset.sum_filter, Finset.sum_product]
  rw [hG, sq, Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs with h
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  · simp

lemma card_CPs_le (hj : 2 ≤ j) : ((CPs p j B).card : ℝ) ≤ ((p : ℝ) - 1) * (2 * (RB p j B).card) := by
  have h := sum_Cl_le' p j B hj
  have e : ((CPs p j B).card : ℝ) =
      ∑ a ∈ Ds p j, ∑ b ∈ Ds p j, if Cl p j B a b then (1 : ℝ) else 0 := by
    unfold CPs
    rw [Finset.card_filter]; push_cast
    rw [Finset.sum_product]
  rw [e]; exact h

/-- **(B-G)** `q⁻¹ Σ_x |G(x)|² ≤ |CP|² K` -/
lemma sum_normsq_Gc_le (K : ℝ)
    (hKF : ∀ η ∈ Ds p j, (∑ x : ZMod (p ^ j), ‖Fe F w p j β η x‖ ^ 4) / (p ^ j : ℝ) ≤ K) :
    (∑ x : ZMod (p ^ j), ‖Gc p j B F w β x‖ ^ 2) / (p ^ j : ℝ) ≤ ((CPs p j B).card : ℝ) ^ 2 * K := by
  have hq : (0 : ℝ) < (p : ℝ) ^ j := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) j
  set N := ((CPs p j B).card : ℝ)
  have hpt : ∀ x, ‖Gc p j B F w β x‖ ^ 2 ≤ N * ∑ ab ∈ CPs p j B,
      (‖Fe F w p j β ab.1 x‖ ^ 4 + ‖Fe F w p j β ab.2 x‖ ^ 4) / 2 := by
    intro x
    have h1 : ‖Gc p j B F w β x‖ ≤ ∑ ab ∈ CPs p j B, ‖Fe F w p j β ab.1 x‖ * ‖Fe F w p j β ab.2 x‖ := by
      unfold Gc; refine (norm_sum_le _ _).trans (le_of_eq ?_)
      simp_rw [norm_mul]
    have h2 := sq_sum_le_card_mul_sum_sq (s := CPs p j B)
      (f := fun ab => ‖Fe F w p j β ab.1 x‖ * ‖Fe F w p j β ab.2 x‖)
    calc ‖Gc p j B F w β x‖ ^ 2
        ≤ (∑ ab ∈ CPs p j B, ‖Fe F w p j β ab.1 x‖ * ‖Fe F w p j β ab.2 x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ N * ∑ ab ∈ CPs p j B, (‖Fe F w p j β ab.1 x‖ * ‖Fe F w p j β ab.2 x‖) ^ 2 := h2
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ab _ => ?_) (by positivity)
          nlinarith [sq_nonneg (‖Fe F w p j β ab.1 x‖ ^ 2 - ‖Fe F w p j β ab.2 x‖ ^ 2)]
  have hK0 : ∀ ab ∈ CPs p j B, ((∑ x : ZMod (p ^ j), ‖Fe F w p j β ab.1 x‖ ^ 4) / (p ^ j : ℝ) +
      (∑ x : ZMod (p ^ j), ‖Fe F w p j β ab.2 x‖ ^ 4) / (p ^ j : ℝ)) / 2 ≤ K := by
    intro ab hab
    have hm := (Finset.mem_product.mp (Finset.mem_filter.mp hab).1)
    have := hKF ab.1 hm.1
    have := hKF ab.2 hm.2
    linarith
  calc (∑ x : ZMod (p ^ j), ‖Gc p j B F w β x‖ ^ 2) / (p ^ j : ℝ)
      ≤ (∑ x : ZMod (p ^ j), N * ∑ ab ∈ CPs p j B,
          (‖Fe F w p j β ab.1 x‖ ^ 4 + ‖Fe F w p j β ab.2 x‖ ^ 4) / 2) / (p ^ j : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => hpt x) hq.le
    _ = N * ∑ ab ∈ CPs p j B, ((∑ x : ZMod (p ^ j), ‖Fe F w p j β ab.1 x‖ ^ 4) / (p ^ j : ℝ) +
          (∑ x : ZMod (p ^ j), ‖Fe F w p j β ab.2 x‖ ^ 4) / (p ^ j : ℝ)) / 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun ab _ => ?_
        rw [← Finset.sum_div, Finset.sum_add_distrib]
        field_simp
    _ ≤ N * ∑ _ab ∈ CPs p j B, K :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hK0) (by positivity)
    _ = N ^ 2 * K := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- **(B-Γ bound)** -/
lemma norm_Gamma_le (K : ℝ)
    (hKF : ∀ η ∈ Ds p j, (∑ x : ZMod (p ^ j), ‖Fe F w p j β η x‖ ^ 4) / (p ^ j : ℝ) ≤ K) :
    ‖(∑ x : ZMod (p ^ j), Gc p j B F w β x * (∑ c ∈ Ds p j, Fe F w p j β c x) ^ 2) / (p ^ j : ℂ)‖ ≤
      6 * (((CPs p j B).card : ℝ) ^ 2 * K) +
        (∑ x : ZMod (p ^ j), ‖∑ c ∈ Ds p j, Fe F w p j β c x‖ ^ 4) / (p ^ j : ℝ) / 24 := by
  have hq : (0 : ℝ) < (p : ℝ) ^ j := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) j
  have hG := sum_normsq_Gc_le p j B F w β K hKF
  rw [norm_div, show ‖((p : ℂ) ^ j)‖ = (p : ℝ) ^ j by rw [norm_pow, Complex.norm_natCast]]
  have hpt : ∀ x : ZMod (p ^ j), ‖Gc p j B F w β x * (∑ c ∈ Ds p j, Fe F w p j β c x) ^ 2‖ ≤
      6 * ‖Gc p j B F w β x‖ ^ 2 + ‖∑ c ∈ Ds p j, Fe F w p j β c x‖ ^ 4 / 24 := by
    intro x
    rw [norm_mul, norm_pow]
    nlinarith [sq_nonneg (‖Gc p j B F w β x‖ - ‖∑ c ∈ Ds p j, Fe F w p j β c x‖ ^ 2 / 12)]
  calc ‖∑ x : ZMod (p ^ j), Gc p j B F w β x * (∑ c ∈ Ds p j, Fe F w p j β c x) ^ 2‖ /
        (p : ℝ) ^ j
      ≤ (∑ x : ZMod (p ^ j), (6 * ‖Gc p j B F w β x‖ ^ 2 +
          ‖∑ c ∈ Ds p j, Fe F w p j β c x‖ ^ 4 / 24)) / (p : ℝ) ^ j :=
        div_le_div_of_nonneg_right ((norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => hpt x))
          hq.le
    _ = 6 * ((∑ x : ZMod (p ^ j), ‖Gc p j B F w β x‖ ^ 2) / (p : ℝ) ^ j) +
          (∑ x : ZMod (p ^ j), ‖∑ c ∈ Ds p j, Fe F w p j β c x‖ ^ 4) / (p : ℝ) ^ j / 24 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]; ring
    _ ≤ _ := by gcongr

/-- the six pairs of positions -/
def PR : Finset (Fin 4 × Fin 4) := Finset.univ.filter (fun k => k.1 < k.2)

lemma card_PR : PR.card = 6 := by decide
lemma card_offDiag_PR : PR.offDiag.card = 30 := by decide

/-- no two entries of the tuple are close -/
def NC (η : Fin 4 → (ZMod (p ^ j))ˣ) : Prop := ∀ k ∈ PR, ¬ Cl p j B (η k.1) (η k.2)

/-- the number of close pairs of entries -/
noncomputable def mult (η : Fin 4 → (ZMod (p ^ j))ˣ) : ℕ :=
  (PR.filter (fun k => Cl p j B (η k.1) (η k.2))).card

/-- **(B)** reduction to tuples without close pairs:
`J ≤ (4/3)|Σ_{NC} t| + 352 (p-1)² |RB|² K` -/
lemma reduce_NC (hj : 2 ≤ j) (K : ℝ) (hK0 : 0 ≤ K) (hK : ∀ η ∈ T4 p j, ‖tt F w p j β η‖ ≤ K)
    (hKF : ∀ η ∈ Ds p j, (∑ x : ZMod (p ^ j), ‖Fe F w p j β η x‖ ^ 4) / (p ^ j : ℝ) ≤ K)
    (J : ℝ) (hJ : (J : ℂ) = ∑ η ∈ T4 p j, tt F w p j β η)
    (hJS : (∑ x : ZMod (p ^ j), ‖∑ c ∈ Ds p j, Fe F w p j β c x‖ ^ 4) / (p ^ j : ℝ) = J) :
    J ≤ 4 / 3 * ‖∑ η ∈ (T4 p j).filter (NC p j B), tt F w p j β η‖ +
      352 * ((p : ℝ) - 1) ^ 2 * ((RB p j B).card : ℝ) ^ 2 * K := by
  set Γ0 := ∑ η ∈ T4 p j, (if Cl p j B (η 0) (η 1) then tt F w p j β η else 0)
  set R := ((RB p j B).card : ℝ)
  have hp1 : (0 : ℝ) ≤ (p : ℝ) - 1 := by
    have : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    linarith
  -- (1)–(2): `Σ_η m(η) t(η) = 6 Γ0`
  have hm : ∀ η : Fin 4 → (ZMod (p ^ j))ˣ, (mult p j B η : ℂ) * tt F w p j β η =
      ∑ k ∈ PR, (if Cl p j B (η k.1) (η k.2) then tt F w p j β η else 0) := by
    intro η
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl
  have hsum6 : ∑ η ∈ T4 p j, (mult p j B η : ℂ) * tt F w p j β η = 6 * Γ0 := by
    simp_rw [hm]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (g := fun _ => Γ0) fun (k : Fin 4 × Fin 4) hk =>
      sum_pair_eq p j B F w β k.1 k.2 (by simpa [PR] using hk)]
    rw [Finset.sum_const, card_PR]; simp
  -- (3): the remainder term
  set E : (Fin 4 → (ZMod (p ^ j))ˣ) → ℂ := fun η =>
    ((mult p j B η : ℂ) - (if 1 ≤ mult p j B η then 1 else 0)) * tt F w p j β η
  have hsplit : ∑ η ∈ T4 p j, tt F w p j β η =
      ∑ η ∈ (T4 p j).filter (NC p j B), tt F w p j β η + (6 * Γ0 - ∑ η ∈ T4 p j, E η) := by
    rw [← Finset.sum_filter_add_sum_filter_not (T4 p j) (NC p j B), ← hsum6,
      ← Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun η _ => ?_
    have hiff : ¬ NC p j B η ↔ 1 ≤ mult p j B η := by
      unfold NC mult
      rw [Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    simp only [E]
    by_cases h : NC p j B η
    · have : ¬ 1 ≤ mult p j B η := fun h' => (hiff.mpr h') h
      simp [h, this]
    · have : 1 ≤ mult p j B η := hiff.mp h
      simp [h, this]
      ring
  -- (4): the remainder is bounded by the number of pairs of close pairs
  have hpt : ∀ η ∈ T4 p j, ‖E η‖ ≤ (((mult p j B η : ℝ)) ^ 2 - mult p j B η) * K := by
    intro η hη
    simp only [E]
    rw [norm_mul]
    set m := mult p j B η
    have hnorm : ‖(m : ℂ) - (if 1 ≤ m then 1 else 0)‖ ≤ (m : ℝ) ^ 2 - m := by
      by_cases hm : 1 ≤ m
      · rw [if_pos hm, (show ((m : ℂ) - 1) = (((m : ℝ) - 1 : ℝ) : ℂ) by push_cast; ring),
          Complex.norm_real, Real.norm_eq_abs]
        have : (1 : ℝ) ≤ m := by exact_mod_cast hm
        rw [abs_of_nonneg (by linarith)]
        nlinarith
      · rw [if_neg hm]
        have : m = 0 := by omega
        simp [this]
    exact mul_le_mul hnorm (hK η hη) (norm_nonneg _) (le_trans (norm_nonneg _) hnorm)
  -- (5): `Σ_η (m² - m) = Σ_{k ≠ k'} #{both close}`
  have hoff : ∀ η : Fin 4 → (ZMod (p ^ j))ˣ, ((mult p j B η : ℝ)) ^ 2 - mult p j B η =
      ∑ kk ∈ PR.offDiag, (if Cl p j B (η kk.1.1) (η kk.1.2) ∧ Cl p j B (η kk.2.1) (η kk.2.2)
        then (1 : ℝ) else 0) := by
    intro η
    rw [Finset.sum_boole]
    have e : PR.offDiag.filter (fun kk : (Fin 4 × Fin 4) × (Fin 4 × Fin 4) =>
        Cl p j B (η kk.1.1) (η kk.1.2) ∧ Cl p j B (η kk.2.1) (η kk.2.2)) =
        (PR.filter (fun k => Cl p j B (η k.1) (η k.2))).offDiag := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_offDiag]
      tauto
    rw [e, Finset.offDiag_card]
    unfold mult
    set c := (PR.filter (fun k => Cl p j B (η k.1) (η k.2))).card
    rw [Nat.cast_sub (Nat.le_mul_self c)]; push_cast; ring
  have hcount : ∑ η ∈ T4 p j, (((mult p j B η : ℝ)) ^ 2 - mult p j B η) ≤
      30 * (((p : ℝ) - 1) ^ 2 * (2 * R) ^ 2) := by
    simp_rw [hoff]
    rw [Finset.sum_comm]
    calc ∑ kk ∈ PR.offDiag, ∑ η ∈ T4 p j, (if Cl p j B (η kk.1.1) (η kk.1.2) ∧
          Cl p j B (η kk.2.1) (η kk.2.2) then (1 : ℝ) else 0)
        ≤ ∑ _kk ∈ PR.offDiag, (((p : ℝ) - 1) ^ 2 * (2 * R) ^ 2) := by
          refine Finset.sum_le_sum fun kk hkk => ?_
          obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.mp hkk
          have h1' : kk.1.1 < kk.1.2 := by simpa [PR] using h1
          have h2' : kk.2.1 < kk.2.2 := by simpa [PR] using h2
          have hne : kk.1.1 ≠ kk.2.1 ∨ kk.1.2 ≠ kk.2.2 := by
            by_contra hc
            push Not at hc
            exact h3 (Prod.ext hc.1 hc.2)
          rw [← card_filter_T4]
          exact count_two p j B hj _ _ _ _ h1' h2' hne
      _ = _ := by rw [Finset.sum_const, card_offDiag_PR]; simp
  have hE : ‖∑ η ∈ T4 p j, E η‖ ≤ 30 * (((p : ℝ) - 1) ^ 2 * (2 * R) ^ 2) * K := by
    calc ‖∑ η ∈ T4 p j, E η‖ ≤ ∑ η ∈ T4 p j, ‖E η‖ := norm_sum_le _ _
      _ ≤ ∑ η ∈ T4 p j, (((mult p j B η : ℝ)) ^ 2 - mult p j B η) * K :=
          Finset.sum_le_sum hpt
      _ = (∑ η ∈ T4 p j, (((mult p j B η : ℝ)) ^ 2 - mult p j B η)) * K := by
          rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcount hK0
  -- (6): combine
  have hJ0 : 0 ≤ J := by
    rw [← hJS]; positivity
  have hΓ : ‖Γ0‖ ≤ 6 * (((CPs p j B).card : ℝ) ^ 2 * K) + J / 24 := by
    have := norm_Gamma_le p j B F w β K hKF
    rw [← sum_pair01, hJS] at this
    exact this
  have hCP := card_CPs_le p j B hj
  have hCP2 : ((CPs p j B).card : ℝ) ^ 2 * K ≤ 4 * (((p : ℝ) - 1) ^ 2 * R ^ 2 * K) := by
    have h0 : (0 : ℝ) ≤ (CPs p j B).card := by positivity
    have : ((CPs p j B).card : ℝ) ^ 2 ≤ (((p : ℝ) - 1) * (2 * R)) ^ 2 :=
      pow_le_pow_left₀ h0 hCP 2
    nlinarith
  have hmain : J ≤ ‖∑ η ∈ (T4 p j).filter (NC p j B), tt F w p j β η‖ + 6 * ‖Γ0‖ +
      ‖∑ η ∈ T4 p j, E η‖ := by
    have h := congrArg norm hJ
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hJ0, hsplit] at h
    rw [h]
    calc ‖∑ η ∈ (T4 p j).filter (NC p j B), tt F w p j β η + (6 * Γ0 - ∑ η ∈ T4 p j, E η)‖
        ≤ ‖∑ η ∈ (T4 p j).filter (NC p j B), tt F w p j β η‖ + ‖6 * Γ0 - ∑ η ∈ T4 p j, E η‖ :=
          norm_add_le _ _
      _ ≤ ‖∑ η ∈ (T4 p j).filter (NC p j B), tt F w p j β η‖ + (‖6 * Γ0‖ + ‖∑ η ∈ T4 p j, E η‖) :=
          by gcongr; exact norm_sub_le _ _
      _ = _ := by rw [norm_mul]; norm_num; ring
  have hE' : ‖∑ η ∈ T4 p j, E η‖ ≤ 120 * (((p : ℝ) - 1) ^ 2 * R ^ 2 * K) := by
    calc _ ≤ 30 * (((p : ℝ) - 1) ^ 2 * (2 * R) ^ 2) * K := hE
      _ = _ := by ring
  have hX : 0 ≤ ((p : ℝ) - 1) ^ 2 * R ^ 2 * K := by positivity
  nlinarith

end MuZero.Up4B

namespace MuZero.Up4C
open Up4A Up4B

variable (p j : ℕ) [hpf : Fact p.Prime]

/-- **ratio_rep**: if `b u ≡ c v (mod p^j)` with `0 < |b|, |c| ≤ H < p^{j - ⌊j/2⌋}`, then
`u/v` has a representative of height `≤ H` modulo `Q = p^{⌊j/2⌋}` (cancel the common power
of `p`). -/
lemma ratio_rep (u v : (ZMod (p ^ j))ˣ) (b c : ℤ) (hb : b ≠ 0) (hc : c ≠ 0) (H : ℝ)
    (hbH : (|b| : ℝ) ≤ H) (hcH : (|c| : ℝ) ≤ H) (hHj : H < (p : ℝ) ^ (j - j / 2))
    (h : (b : ZMod (p ^ j)) * u = (c : ZMod (p ^ j)) * v) :
    HasRepOfHeight p (j / 2) (red p j (u * v⁻¹)) H := by
  have hp := (Fact.out : p.Prime)
  set ρ := u * v⁻¹
  have hρ : (b : ZMod (p ^ j)) * ρ = c := by
    simp only [ρ, Units.val_mul]
    rw [← mul_assoc, h, mul_assoc, Units.mul_inv, mul_one]
  -- an integer lift `e` of `ρ`, prime to `p`
  set e : ℕ := (ρ : ZMod (p ^ j)).val
  have hej : j ≠ 0 := by
    rintro rfl
    simp at hHj
    linarith [abs_pos.mpr hb, (show (1 : ℝ) ≤ |(b : ℝ)| by exact_mod_cast Int.one_le_abs hb)]
  haveI : NeZero (p ^ j) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have he : ((e : ℤ) : ZMod (p ^ j)) = ρ := by simp [e]
  have hecop : ¬ (p : ℤ) ∣ e := by
    intro hd
    have hu := ρ.isUnit
    rw [← he] at hu
    obtain ⟨t, ht⟩ := hd
    rw [ht] at hu
    push_cast at hu
    have : IsUnit ((p : ZMod (p ^ j))) := isUnit_of_mul_isUnit_left hu
    rw [ZMod.isUnit_iff_coprime] at this
    exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd this (dvd_pow_self p hej))
  have hdiv : ((p ^ j : ℕ) : ℤ) ∣ b * e - c := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [show ((e : ℕ) : ZMod (p ^ j)) = ρ from ZMod.natCast_zmod_val _, hρ, sub_self]
  -- the `p`-part of `b`
  obtain ⟨k, b'', hb'', hbk⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hb) p
    hp.one_lt.ne'
  have hb''0 : b'' ≠ 0 := by rintro rfl; simp at hbk; exact hb hbk
  have hpk : ((p : ℝ) ^ k) ≤ |(b : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, hbk]; push_cast
    have : (1 : ℝ) ≤ b'' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hb''0
    nlinarith [pow_pos (show (0 : ℝ) < p by exact_mod_cast hp.pos) k]
  have hkj : k < j - j / 2 := by
    by_contra hk
    push Not at hk
    have : (p : ℝ) ^ (j - j / 2) ≤ (p : ℝ) ^ k := pow_le_pow_right₀ (by exact_mod_cast hp.one_lt.le) hk
    linarith
  have hpkb : ((p : ℤ) ^ k) ∣ b := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast, hbk]
    exact dvd_mul_right _ _
  obtain ⟨b', rfl⟩ := hpkb
  have hb' : ¬ (p : ℤ) ∣ b' := by
    intro hd
    apply hb''
    have h1 : b'.natAbs = b'' := by
      have := hbk
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at this
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos k) this
    rw [← h1]; exact Int.natAbs_dvd_natAbs.mpr hd |>.trans (by simp)
  have hqk : ((p : ℤ) ^ k) ∣ ((p ^ j : ℕ) : ℤ) := by
    push_cast; exact pow_dvd_pow _ (by omega)
  have hpkc : ((p : ℤ) ^ k) ∣ c := by
    have h1 : ((p : ℤ) ^ k) ∣ (p : ℤ) ^ k * b' * e := by
      rw [mul_assoc]; exact dvd_mul_right _ _
    have := dvd_sub h1 (hqk.trans hdiv)
    simpa using this
  obtain ⟨c', rfl⟩ := hpkc
  have hpk0 : ((p : ℤ) ^ k) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  obtain ⟨t, ht⟩ := hdiv
  have hq : ((p ^ j : ℕ) : ℤ) = (p : ℤ) ^ k * (p : ℤ) ^ (j - k) := by
    push_cast; rw [← pow_add]; congr 1; omega
  have ht' : b' * e - c' = (p : ℤ) ^ (j - k) * t := by
    have : (p : ℤ) ^ k * (b' * e - c') = (p : ℤ) ^ k * ((p : ℤ) ^ (j - k) * t) := by
      rw [mul_sub, ← mul_assoc, ← mul_assoc, ← hq]; linear_combination ht
    exact mul_left_cancel₀ hpk0 this
  have hc' : ¬ (p : ℤ) ∣ c' := by
    intro hd
    have h1 : (p : ℤ) ∣ (p : ℤ) ^ (j - k) * t := dvd_mul_of_dvd_left
      (dvd_pow_self _ (by omega)) _
    have h2 : (p : ℤ) ∣ b' * e := by
      have := dvd_add h1 hd
      rwa [← ht', sub_add_cancel] at this
    rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_or_dvd h2 with h3 | h3
    · exact hb' h3
    · exact hecop h3
  -- the congruence modulo `Q`
  have hQ : ((p : ℤ) ^ (j / 2)) ∣ b' * e - c' := by
    rw [ht']; exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  have hredρ : ((e : ℕ) : ZMod (p ^ (j / 2))) = (red p j ρ : ZMod (p ^ (j / 2))) := by
    simp only [red, ZMod.unitsMap, Units.coe_map, MonoidHom.coe_coe, ZMod.castHom_apply]
    rw [← ZMod.natCast_zmod_val (ρ : ZMod (p ^ j)), ZMod.cast_natCast (pow_dvd_pow p (Nat.div_le_self j 2))]
  have hcongQ : ((b' : ZMod (p ^ (j / 2)))) * (red p j ρ : ZMod (p ^ (j / 2))) = c' := by
    rw [← hredρ]
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (b' * e - c') (p ^ (j / 2))).mpr (by exact_mod_cast hQ)
    push_cast at this
    exact sub_eq_zero.mp this
  -- the representative `c'/b'`
  have hb'0 : b' ≠ 0 := by rintro rfl; exact hb (by simp)
  set r : ℚ := Rat.divInt c' b'
  have hnum : r.num ∣ c' := Rat.num_dvd c' hb'0
  have hden : (r.den : ℤ) ∣ b' := Rat.den_dvd c' b'
  have hcross : r.num * b' = c' * r.den := by
    have h1 : (r.num : ℚ) / r.den = (c' : ℚ) / b' := by
      rw [Rat.num_div_den]; simp [r, Rat.divInt_eq_div]
    have hd0 : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
    have hb0 : (b' : ℚ) ≠ 0 := by exact_mod_cast hb'0
    rw [div_eq_div_iff hd0 hb0] at h1
    exact_mod_cast h1
  have habs_b : (|b'| : ℝ) ≤ H := by
    refine le_trans ?_ hbH
    push_cast; rw [abs_mul]
    have : (1 : ℝ) ≤ |(p : ℝ) ^ k| := by
      rw [abs_of_pos (pow_pos (by exact_mod_cast hp.pos) k)]
      exact one_le_pow₀ (by exact_mod_cast hp.one_lt.le)
    nlinarith [abs_nonneg (b' : ℝ)]
  have habs_c : (|c'| : ℝ) ≤ H := by
    refine le_trans ?_ hcH
    push_cast; rw [abs_mul]
    have : (1 : ℝ) ≤ |(p : ℝ) ^ k| := by
      rw [abs_of_pos (pow_pos (by exact_mod_cast hp.pos) k)]
      exact one_le_pow₀ (by exact_mod_cast hp.one_lt.le)
    nlinarith [abs_nonneg (c' : ℝ)]
  refine ⟨r, ?_, ?_, ?_, ?_⟩
  · unfold ratHeight
    refine max_le ?_ ?_
    · have h1 : |r.num| ≤ |c'| := Int.le_of_dvd (abs_pos.mpr (by rintro rfl; exact hc (by simp)))
        ((abs_dvd_abs _ _).mpr hnum)
      exact le_trans (by exact_mod_cast h1) habs_c
    · have h1 : (r.den : ℤ) ≤ |b'| := Int.le_of_dvd (abs_pos.mpr hb'0) ((dvd_abs _ _).mpr hden)
      exact le_trans (by exact_mod_cast h1) habs_b
  · exact fun hd => hc' (hd.trans hnum)
  · exact fun hd => hb' ((Int.natCast_dvd_natCast.mpr hd).trans hden)
  · -- `num ≡ ξ den` after cancelling `b'`
    have hnat : IsUnit ((b'.natAbs : ZMod (p ^ (j / 2)))) := by
      rw [ZMod.isUnit_iff_coprime]
      refine Nat.Coprime.pow_right _ ?_
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
      intro hd; exact hb' (Int.natCast_dvd.mpr hd)
    have hbu : IsUnit ((b' : ZMod (p ^ (j / 2)))) := by
      rcases Int.natAbs_eq b' with h | h
      · rw [h, Int.cast_natCast]; exact hnat
      · rw [h, Int.cast_neg, Int.cast_natCast]; exact hnat.neg
    apply hbu.mul_right_cancel
    have := congrArg (fun z : ℤ => (z : ZMod (p ^ (j / 2)))) hcross
    push_cast at this
    rw [this, ← hcongQ]; ring

section Minors
variable {R : Type*} [CommRing R]

/-- the signed maximal minors of three rows in `R⁴` -/
def mv (x : Fin 3 → Fin 4 → R) (k : Fin 4) : R :=
  (-1) ^ (k : ℕ) * ((Matrix.of x).submatrix id k.succAbove).det

/-- **(M1)** expansion along the first row -/
lemma det_cons_eq (y : Fin 4 → R) (x : Fin 3 → Fin 4 → R) :
    (Matrix.of (Fin.cons y x : Fin 4 → Fin 4 → R)).det = ∑ k, y k * mv x k := by
  rw [Matrix.det_succ_row_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [mv, Matrix.of_apply, Fin.cons_zero]
  have : (Matrix.of (Fin.cons y x : Fin 4 → Fin 4 → R)).submatrix Fin.succ k.succAbove =
      (Matrix.of x).submatrix id k.succAbove := by
    ext a b; simp
  rw [this]; ring

lemma mv_map {S : Type*} [CommRing S] (f : R →+* S) (x : Fin 3 → Fin 4 → R) (k : Fin 4) :
    f (mv x k) = mv (fun i l => f (x i l)) k := by
  simp only [mv, map_mul, map_pow, map_neg, map_one]
  congr 1
  rw [RingHom.map_det]
  congr 1

/-- **(M5)** a square matrix killing a vector with a unit entry has determinant zero -/
lemma det_eq_zero_of_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (v : Fin n → R) (i₀ : Fin n)
    (hv : IsUnit (v i₀)) (h : A.mulVec v = 0) : A.det = 0 := by
  have h1 : (A.adjugate * A).mulVec v = 0 := by rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
  rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
  have := congrFun h1 i₀
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
  exact (hv.mul_left_eq_zero).mp this

/-- **(M4)** rows annihilated by `η` give `b_i η_l = b_l η_i` -/
lemma mv_cross (x : Fin 3 → Fin 4 → R) (η : Fin 4 → R) (hη : IsUnit (η 0))
    (hx : ∀ i, ∑ l, x i l * η l = 0) (i l : Fin 4) : mv x i * η l = mv x l * η i := by
  set y : Fin 4 → R := Pi.single i (η l) - Pi.single l (η i)
  have hA : (Matrix.of (Fin.cons y x : Fin 4 → Fin 4 → R)).mulVec η = 0 := by
    funext r
    refine Fin.cases ?_ (fun r' => ?_) r
    · simp only [Matrix.mulVec, Matrix.of_apply, Fin.cons_zero, dotProduct, Pi.zero_apply, y,
        Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      simp [Pi.single_apply, mul_comm]
    · simp only [Matrix.mulVec, Matrix.of_apply, Fin.cons_succ, dotProduct, Pi.zero_apply]
      exact hx r'
  have h0 := det_eq_zero_of_mulVec _ η 0 hη hA
  rw [det_cons_eq] at h0
  simp only [y, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib] at h0
  simp only [Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] at h0
  linear_combination h0

end Minors

/-- **(M2)** `|b_k| ≤ 6A³` for entries bounded by `A` -/
lemma abs_mv_le (x : Fin 3 → Fin 4 → ℤ) (A : ℤ) (hA : ∀ i l, |x i l| ≤ A) (k : Fin 4) :
    |mv x k| ≤ 6 * A ^ 3 := by
  unfold mv
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  set N := (Matrix.of x).submatrix id k.succAbove
  have hN : ∀ i l, |N i l| ≤ A := fun i l => hA i (k.succAbove l)
  have hA0 : 0 ≤ A := le_trans (abs_nonneg _) (hA 0 0)
  rw [Matrix.det_apply]
  calc |∑ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ • ∏ i, N (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin 3), |Equiv.Perm.sign σ • ∏ i, N (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin 3), A ^ 3 := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [Units.smul_def, zsmul_eq_mul, abs_mul]
        have h1 : |((Equiv.Perm.sign σ : ℤˣ) : ℤ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [Int.cast_id, h1, one_mul, Finset.abs_prod]
        calc ∏ i, |N (σ i) i| ≤ ∏ _i : Fin 3, A :=
              Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => hN _ _)
          _ = A ^ 3 := by simp
    _ = 6 * A ^ 3 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
        simp [Nat.factorial]

/-- **(M3)** three independent rows have a nonzero maximal minor -/
lemma exists_mv_ne_zero (x : Fin 3 → Fin 4 → ℤ)
    (hx : LinearIndependent ℚ (fun i => fun l => (x i l : ℚ))) : ∃ k, mv x k ≠ 0 := by
  set xq : Fin 3 → Fin 4 → ℚ := fun i => fun l => (x i l : ℚ)
  have hspan : Submodule.span ℚ (Set.range xq) ≠ ⊤ := by
    intro htop
    have h1 := finrank_range_le_card (R := ℚ) xq
    unfold Set.finrank at h1
    rw [htop, finrank_top, Module.finrank_fin_fun, Fintype.card_fin] at h1
    omega
  have hk : ∃ k : Fin 4, (Pi.single k 1 : Fin 4 → ℚ) ∉ Submodule.span ℚ (Set.range xq) := by
    by_contra hall
    push Not at hall
    apply hspan
    rw [eq_top_iff, ← (Pi.basisFun ℚ (Fin 4)).span_eq, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    simpa using hall k
  obtain ⟨k, hk⟩ := hk
  refine ⟨k, fun h0 => ?_⟩
  have hind : LinearIndependent ℚ (Fin.cons (Pi.single k 1) xq : Fin 4 → Fin 4 → ℚ) :=
    hx.finCons hk
  have hunit : IsUnit (Matrix.of (Fin.cons (Pi.single k 1) xq : Fin 4 → Fin 4 → ℚ)) :=
    Matrix.linearIndependent_row_iff_isUnit.mp hind
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [det_cons_eq] at hdet
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] at hdet
  have : mv xq k = ((mv x k : ℤ) : ℚ) := (mv_map (Int.castRingHom ℚ) x k).symm
  rw [this, h0, Int.cast_zero] at hdet
  exact not_isUnit_zero hdet

/-- the solutions of `Σ η_k n_k ≡ 0 (q)` with `n ∈ idx⁴` -/
noncomputable def Sol (β : ℝ) (η : Fin 4 → (ZMod (p ^ j))ˣ) : Finset (Fin 4 → ℕ) :=
  (Fintype.piFinset (fun _ => idx p (Zpar p β))).filter
    (fun n => ∑ k, (η k : ZMod (p ^ j)) * (n k : ZMod (p ^ j)) = 0)

/-- the rational vector of `n` -/
def toQ (n : Fin 4 → ℕ) : Fin 4 → ℚ := fun k => (n k : ℚ)

/-- three linearly independent solutions -/
def D3 (β : ℝ) (η : Fin 4 → (ZMod (p ^ j))ˣ) : Prop :=
  ∃ n₁ ∈ Sol p j β η, ∃ n₂ ∈ Sol p j β η, ∃ n₃ ∈ Sol p j β η,
    LinearIndependent ℚ ![toQ n₁, toQ n₂, toQ n₃]

lemma mem_Sol {β : ℝ} {η : Fin 4 → (ZMod (p ^ j))ˣ} {n : Fin 4 → ℕ} :
    n ∈ Sol p j β η ↔ (∀ k, n k ∈ idx p (Zpar p β)) ∧
      ∑ k, (η k : ZMod (p ^ j)) * (n k : ZMod (p ^ j)) = 0 := by
  simp [Sol, Fintype.mem_piFinset]

lemma Sol_bound {β : ℝ} {η : Fin 4 → (ZMod (p ^ j))ˣ} {n : Fin 4 → ℕ} (hn : n ∈ Sol p j β η)
    (k : Fin 4) : 1 ≤ n k ∧ n k ≤ ⌊Zpar p β⌋₊ := by
  have := ((mem_Sol p j).mp hn).1 k
  simp only [idx, Finset.mem_filter, Finset.mem_Icc] at this
  exact this.1

/-- the residues counted by `R₀` -/
noncomputable def R0set (β : ℝ) : Finset (ZMod (p ^ (j / 2)))ˣ :=
  Finset.univ.filter (fun η => η ∈ Delta p (j / 2) ∧ HasRepOfHeight p (j / 2) η (6 * Zpar p β ^ 3))

lemma card_R0set (β : ℝ) : (R0set p j β).card = R0 p j β := rfl

/-- **(D3)** three independent solutions: every `η_l/η_0` has a representative of height
`≤ 6Z³` modulo `Q` -/
lemma D3_rep (β : ℝ) (η : Fin 4 → (ZMod (p ^ j))ˣ) (hD : D3 p j β η)
    (hsize : 6 * Zpar p β ^ 3 < (p : ℝ) ^ (j - j / 2)) (l : Fin 4) :
    HasRepOfHeight p (j / 2) (red p j (η l * (η 0)⁻¹)) (6 * Zpar p β ^ 3) := by
  obtain ⟨n₁, h₁, n₂, h₂, n₃, h₃, hind⟩ := hD
  set nn : Fin 3 → Fin 4 → ℕ := ![n₁, n₂, n₃]
  have hsol : ∀ i, nn i ∈ Sol p j β η := by
    intro i; fin_cases i <;> assumption
  set x : Fin 3 → Fin 4 → ℤ := fun i l => (nn i l : ℤ)
  have hxq : (fun i => fun l => (x i l : ℚ)) = ![toQ n₁, toQ n₂, toQ n₃] := by
    funext i l; fin_cases i <;> simp [x, nn, toQ]
  obtain ⟨k0, hk0⟩ := exists_mv_ne_zero x (by rw [hxq]; exact hind)
  set Zf : ℤ := ((⌊Zpar p β⌋₊ : ℕ) : ℤ)
  have hZf : (Zf : ℝ) ≤ Zpar p β := by
    simp only [Zf, Int.cast_natCast]; exact Nat.floor_le (Real.exp_pos _).le
  have hxA : ∀ i l, |x i l| ≤ Zf := by
    intro i l
    have := (Sol_bound p j (hsol i) l).2
    simp only [x, Zf, abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast this
  have hmvb : ∀ k, |((mv x k : ℤ) : ℝ)| ≤ 6 * Zpar p β ^ 3 := by
    intro k
    have h := abs_mv_le x Zf hxA k
    have h' : |((mv x k : ℤ) : ℝ)| ≤ 6 * (Zf : ℝ) ^ 3 := by exact_mod_cast h
    have hZ0 : (0 : ℝ) ≤ Zf := by positivity
    calc |((mv x k : ℤ) : ℝ)| ≤ 6 * (Zf : ℝ) ^ 3 := h'
      _ ≤ 6 * Zpar p β ^ 3 := by gcongr
  -- the congruences modulo `q`
  set xz : Fin 3 → Fin 4 → ZMod (p ^ j) := fun i l => ((x i l : ℤ) : ZMod (p ^ j))
  have hrows : ∀ i, ∑ l, xz i l * (η l : ZMod (p ^ j)) = 0 := by
    intro i
    have := ((mem_Sol p j).mp (hsol i)).2
    simp only [xz, x, Int.cast_natCast]
    rw [← this]; exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have hcross : ∀ a b : Fin 4, ((mv x a : ℤ) : ZMod (p ^ j)) * η b = ((mv x b : ℤ) : ZMod (p ^ j)) * η a := by
    intro a b
    have := mv_cross xz (fun l => (η l : ZMod (p ^ j))) (η 0).isUnit hrows a b
    have e : ∀ c, ((mv x c : ℤ) : ZMod (p ^ j)) = mv xz c := fun c =>
      mv_map (Int.castRingHom (ZMod (p ^ j))) x c
    rw [e, e]; exact this
  have hq : 6 * Zpar p β ^ 3 < (p : ℝ) ^ j := by
    refine lt_of_lt_of_le hsize (pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
      (Nat.sub_le _ _))
  -- all minors are nonzero
  have hall : ∀ k, mv x k ≠ 0 := by
    intro k hk
    apply hk0
    have h1 := hcross k0 k
    rw [hk, Int.cast_zero, zero_mul] at h1
    have h2 : ((mv x k0 : ℤ) : ZMod (p ^ j)) = 0 := by
      exact (η k).isUnit.mul_left_eq_zero.mp h1
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
    by_contra hne
    have := Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr h2)
    have h3 : ((p ^ j : ℕ) : ℝ) ≤ |((mv x k0 : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast this
    push_cast at h3
    linarith [hmvb k0]
  exact ratio_rep p j (η l) (η 0) (mv x 0) (mv x l) (hall 0) (hall l) _ (hmvb 0) (hmvb l) hsize
    (hcross 0 l)

/-- **(D3 count)** at most `(p-1) R₀³` tuples have three independent solutions -/
lemma D3_count (β : ℝ) (hj : 2 ≤ j) (hsize : 6 * Zpar p β ^ 3 < (p : ℝ) ^ (j - j / 2)) :
    (((T4 p j).filter (D3 p j β)).card : ℝ) ≤ ((p : ℝ) - 1) * (R0 p j β : ℝ) ^ 3 := by
  have hΔ : ∀ η ∈ T4 p j, ∀ k, η k ∈ Delta p j := fun η hη k => by
    have := Fintype.mem_piFinset.mp hη k; simpa [Ds] using this
  set φ : (Fin 4 → (ZMod (p ^ j))ˣ) → (ZMod (p ^ j))ˣ × ((ZMod (p ^ (j / 2)))ˣ ×
      ((ZMod (p ^ (j / 2)))ˣ × (ZMod (p ^ (j / 2)))ˣ)) := fun η =>
    (η 0, red p j (η 1 * (η 0)⁻¹), red p j (η 2 * (η 0)⁻¹), red p j (η 3 * (η 0)⁻¹))
  have hcard := Finset.card_le_card_of_injOn (s := (T4 p j).filter (D3 p j β))
    (t := Ds p j ×ˢ (R0set p j β ×ˢ (R0set p j β ×ˢ R0set p j β))) φ ?_ ?_
  · rw [Finset.card_product, Finset.card_product, Finset.card_product, card_R0set] at hcard
    have h1 : (((T4 p j).filter (D3 p j β)).card : ℝ) ≤
        ((Ds p j).card : ℝ) * ((R0 p j β : ℝ) * ((R0 p j β : ℝ) * (R0 p j β : ℝ))) := by
      exact_mod_cast hcard
    rw [card_Ds p j (by omega)] at h1
    calc _ ≤ _ := h1
      _ = _ := by ring
  · intro η hη
    obtain ⟨hT, hD⟩ := Finset.mem_filter.mp hη
    have hmem : ∀ l : Fin 4, red p j (η l * (η 0)⁻¹) ∈ R0set p j β := fun l =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        red_mem p j _ (mul_mem (hΔ η hT l) (inv_mem (hΔ η hT 0))), D3_rep p j β η hD hsize l⟩
    exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mp hT 0, Finset.mem_product.mpr
      ⟨hmem 1, Finset.mem_product.mpr ⟨hmem 2, hmem 3⟩⟩⟩
  · intro η hη η' hη' he
    obtain ⟨hT, -⟩ := Finset.mem_filter.mp hη
    obtain ⟨hT', -⟩ := Finset.mem_filter.mp hη'
    simp only [φ, Prod.mk.injEq] at he
    obtain ⟨h0, h1, h2, h3⟩ := he
    have key : ∀ l : Fin 4, red p j (η l * (η 0)⁻¹) = red p j (η' l * (η' 0)⁻¹) → η l = η' l := by
      intro l hl
      have := red_injOn p j hj (mul_mem (hΔ η hT l) (inv_mem (hΔ η hT 0)))
        (mul_mem (hΔ η' hT' l) (inv_mem (hΔ η' hT' 0))) hl
      rw [h0] at this
      exact mul_right_cancel this
    funext k
    fin_cases k
    · exact h0
    · exact key 1 h1
    · exact key 2 h2
    · exact key 3 h3

/-- the gcd of the coordinates -/
def gcd4 (n : Fin 4 → ℕ) : ℕ := Finset.univ.gcd n

/-- on a line through `0`, the gcd of the coordinates determines the point -/
lemma gcd4_injOn {S : Finset (Fin 4 → ℕ)} (hpos : ∀ n ∈ S, ∀ k, 1 ≤ n k)
    (hprop : ∀ n ∈ S, ∀ m ∈ S, ∀ a b : Fin 4, n a * m b = n b * m a) :
    Set.InjOn gcd4 (S : Set (Fin 4 → ℕ)) := by
  intro n hn m hm hg
  rw [Finset.mem_coe] at hn hm
  have key : n 0 * gcd4 m = gcd4 n * m 0 := by
    unfold gcd4
    rw [← normalize_eq (n 0), ← Finset.gcd_mul_left, ← normalize_eq (m 0), ← Finset.gcd_mul_right]
    congr 1; funext k
    exact hprop n hn m hm 0 k
  have hg0 : 0 < gcd4 n := by
    unfold gcd4
    rw [Nat.pos_iff_ne_zero, Ne, Finset.gcd_eq_zero_iff]
    intro h; have := h 0 (Finset.mem_univ _); have := hpos n hn 0; omega
  rw [hg] at key hg0
  have h0 : n 0 = m 0 := by
    have := key; rw [mul_comm (gcd4 m)] at this
    exact Nat.eq_of_mul_eq_mul_right hg0 this
  funext k
  have h1 := hprop n hn m hm k 0
  rw [h0] at h1
  have hm0 := hpos m hm 0
  have : n k * m 0 = m k * m 0 := by rw [h1]; ring
  exact Nat.eq_of_mul_eq_mul_right hm0 this

lemma gcd4_le (n : Fin 4 → ℕ) (k : Fin 4) (hn : 1 ≤ n k) : gcd4 n ≤ n k :=
  Nat.le_of_dvd hn (Finset.gcd_dvd (Finset.mem_univ k))

lemma one_le_gcd4 (n : Fin 4 → ℕ) (hn : 1 ≤ n 0) : 1 ≤ gcd4 n := by
  unfold gcd4
  rw [Nat.one_le_iff_ne_zero, Ne, Finset.gcd_eq_zero_iff]
  intro h; have := h 0 (Finset.mem_univ _); omega

/-- the constant `Σ_{t ≥ 1} t^{-9/8}` -/
noncomputable def zeta98 : ℝ := ∑' t : ℕ, (t : ℝ) ^ (-(9 / 8 : ℝ))

lemma summable98 : Summable (fun t : ℕ => (t : ℝ) ^ (-(9 / 8 : ℝ))) :=
  Real.summable_nat_rpow.mpr (by norm_num)

/-- **(line bound)** pairwise proportional positive points with weights
`g(n) ≤ C ∏ n_k^{-3/8}`, vanishing unless `n_0 > Y'`, have total weight `≤ C ζ(9/8) Y'^{-3/8}` -/
lemma line_sum (S : Finset (Fin 4 → ℕ)) (hpos : ∀ n ∈ S, ∀ k, 1 ≤ n k)
    (hprop : ∀ n ∈ S, ∀ m ∈ S, ∀ a b : Fin 4, n a * m b = n b * m a)
    (g : (Fin 4 → ℕ) → ℝ) (C Y' : ℝ) (hY' : 0 < Y') (hC : 0 ≤ C)
    (hg : ∀ n ∈ S, g n ≤ C * ∏ k, ((n k : ℝ)) ^ (-(3 / 8 : ℝ)))
    (hg0 : ∀ n ∈ S, (n 0 : ℝ) ≤ Y' → g n ≤ 0) :
    ∑ n ∈ S, g n ≤ C * zeta98 * Y' ^ (-(3 / 8 : ℝ)) := by
  have hpt : ∀ n ∈ S, g n ≤ C * Y' ^ (-(3 / 8 : ℝ)) * (gcd4 n : ℝ) ^ (-(9 / 8 : ℝ)) := by
    intro n hn
    have hG1 : (1 : ℝ) ≤ gcd4 n := by exact_mod_cast one_le_gcd4 n (hpos n hn 0)
    by_cases hY : (n 0 : ℝ) ≤ Y'
    · exact (hg0 n hn hY).trans (by positivity)
    push Not at hY
    refine (hg n hn).trans ?_
    rw [Fin.prod_univ_four, show C * Y' ^ (-(3 / 8 : ℝ)) * (gcd4 n : ℝ) ^ (-(9 / 8 : ℝ)) =
      C * (Y' ^ (-(3 / 8 : ℝ)) * (gcd4 n : ℝ) ^ (-(9 / 8 : ℝ))) by ring]
    refine mul_le_mul_of_nonneg_left ?_ hC
    have hk : ∀ k : Fin 4, ((n k : ℝ)) ^ (-(3 / 8 : ℝ)) ≤ (gcd4 n : ℝ) ^ (-(3 / 8 : ℝ)) := by
      intro k
      exact Real.rpow_le_rpow_of_nonpos (by linarith) (by exact_mod_cast gcd4_le n k (hpos n hn k))
        (by norm_num)
    have h0 : ((n 0 : ℝ)) ^ (-(3 / 8 : ℝ)) ≤ Y' ^ (-(3 / 8 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hY' hY.le (by norm_num)
    have hpos' : ∀ k : Fin 4, 0 ≤ ((n k : ℝ)) ^ (-(3 / 8 : ℝ)) := fun k => by positivity
    have e : (gcd4 n : ℝ) ^ (-(9 / 8 : ℝ)) = (gcd4 n : ℝ) ^ (-(3 / 8 : ℝ)) *
        (gcd4 n : ℝ) ^ (-(3 / 8 : ℝ)) * (gcd4 n : ℝ) ^ (-(3 / 8 : ℝ)) := by
      rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]; norm_num
    rw [e]
    calc ((n 0 : ℝ)) ^ (-(3 / 8 : ℝ)) * ((n 1 : ℝ)) ^ (-(3 / 8 : ℝ)) *
          ((n 2 : ℝ)) ^ (-(3 / 8 : ℝ)) * ((n 3 : ℝ)) ^ (-(3 / 8 : ℝ))
        ≤ Y' ^ (-(3 / 8 : ℝ)) * (gcd4 n : ℝ) ^ (-(3 / 8 : ℝ)) * (gcd4 n : ℝ) ^ (-(3 / 8 : ℝ)) *
          (gcd4 n : ℝ) ^ (-(3 / 8 : ℝ)) :=
          mul_le_mul (mul_le_mul (mul_le_mul h0 (hk 1) (hpos' 1) (by positivity)) (hk 2) (hpos' 2)
            (by positivity)) (hk 3) (hpos' 3) (by positivity)
      _ = _ := by ring
  calc ∑ n ∈ S, g n ≤ ∑ n ∈ S, C * Y' ^ (-(3 / 8 : ℝ)) * (gcd4 n : ℝ) ^ (-(9 / 8 : ℝ)) :=
        Finset.sum_le_sum hpt
    _ = C * Y' ^ (-(3 / 8 : ℝ)) * ∑ t ∈ S.image gcd4, (t : ℝ) ^ (-(9 / 8 : ℝ)) := by
        rw [← Finset.mul_sum, Finset.sum_image (fun a ha b hb h => gcd4_injOn hpos hprop ha hb h)]
    _ ≤ C * Y' ^ (-(3 / 8 : ℝ)) * zeta98 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact summable98.sum_le_tsum _ (fun t _ => by positivity)
    _ = _ := by ring

open LatAux in
/-- a subgroup of `ℤ²` with an integral basis `(u, w)` has index `|det(u, w)|` -/
lemma index_of_pair (Λ : AddSubgroup (ℤ × ℤ)) (u w : ℤ × ℤ) (hu : u ∈ Λ) (hw : w ∈ Λ)
    (hd : det2 u w ≠ 0) (hspan : ∀ x ∈ Λ, ∃ a b : ℤ, x = a • u + b • w) :
    Λ.index = (det2 u w).natAbs := by
  let u' : Λ := ⟨u, hu⟩
  let w' : Λ := ⟨w, hw⟩
  have hu0 : u ≠ 0 := by rintro rfl; simp [det2] at hd
  have hli : LinearIndependent ℤ ![u', w'] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h1 : s • u + t • w = 0 := by
      have := congrArg Subtype.val hst; simpa [u', w'] using this
    have h2 := congrArg (det2 u) h1
    rw [det2_add, det2_zsmul, det2_zsmul, det2_self] at h2
    simp only [mul_zero, zero_add, det2, Prod.fst_zero, Prod.snd_zero, sub_self] at h2
    have ht : t = 0 := by
      rcases mul_eq_zero.mp h2 with h | h
      · exact h
      · exact absurd h hd
    subst ht
    rw [zero_smul, add_zero] at h1
    exact ⟨(smul_eq_zero.mp h1).resolve_right hu0, rfl⟩
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range ![u', w']) := by
    rintro ⟨x, hx⟩ -
    obtain ⟨a, b, hab⟩ := hspan x hx
    have hxe : (⟨x, hx⟩ : Λ) = a • u' + b • w' := by
      apply Subtype.ext
      simp only [u', w', AddSubgroup.coe_add, AddSubgroup.coe_zsmul]; exact hab
    rw [hxe]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  let bN : Module.Basis (Fin 2) ℤ Λ := Module.Basis.mk hli hsp
  have hidx := AddSubgroup.index_eq_natAbs_det (Module.Basis.finTwoProd ℤ) Λ bN
  have hdet : (Module.Basis.finTwoProd ℤ).det (fun i => (bN i : ℤ × ℤ)) = det2 u w := by
    rw [Module.Basis.det_apply, Matrix.det_fin_two]
    simp [bN, u', w', Module.Basis.toMatrix_apply, det2]
    ring
  rw [hdet] at hidx
  exact hidx

/-- the integer vector of `n` -/
def toZ (n : Fin 4 → ℕ) : Fin 4 → ℤ := fun k => (n k : ℤ)

/-- a pair `(r₁, r₂)` satisfying the congruence and generating every solution over `ℤ` -/
def PB (β : ℝ) (η : Fin 4 → (ZMod (p ^ j))ˣ) (r1 r2 : Fin 4 → ℤ) : Prop :=
  (∑ k, (η k : ZMod (p ^ j)) * (r1 k : ZMod (p ^ j)) = 0) ∧
    (∑ k, (η k : ZMod (p ^ j)) * (r2 k : ZMod (p ^ j)) = 0) ∧
      ∀ x ∈ Sol p j β η, ∃ a b : ℤ, toZ x = a • r1 + b • r2

lemma pair_indep (n m : Fin 4 → ℕ) (i0 l0 : Fin 4)
    (hdet : (n i0 : ℤ) * m l0 - n l0 * m i0 ≠ 0) : LinearIndependent ℚ ![toQ n, toQ m] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h1 := congrFun hst i0
  have h2 := congrFun hst l0
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, toQ, Pi.zero_apply] at h1 h2
  have hd : ((n i0 : ℚ) * m l0 - n l0 * m i0) ≠ 0 := by exact_mod_cast hdet
  constructor
  · have : s * ((n i0 : ℚ) * m l0 - n l0 * m i0) = 0 := by linear_combination (m l0 : ℚ) * h1 - (m i0 : ℚ) * h2
    exact (mul_eq_zero.mp this).resolve_right hd
  · have : t * ((n i0 : ℚ) * m l0 - n l0 * m i0) = 0 := by linear_combination (n i0 : ℚ) * h2 - (n l0 : ℚ) * h1
    exact (mul_eq_zero.mp this).resolve_right hd

lemma mem_span_of_not_D3 {β : ℝ} {η : Fin 4 → (ZMod (p ^ j))ˣ} (hD3 : ¬ D3 p j β η)
    {n m : Fin 4 → ℕ} (hn : n ∈ Sol p j β η) (hm : m ∈ Sol p j β η)
    (hind : LinearIndependent ℚ ![toQ n, toQ m]) {x : Fin 4 → ℕ} (hx : x ∈ Sol p j β η) :
    toQ x ∈ Submodule.span ℚ (Set.range ![toQ n, toQ m]) := by
  by_contra h
  exact hD3 ⟨x, hx, n, hn, m, hm, hind.finCons h⟩

/-- **(plane basis)** without three independent solutions, two non-proportional solutions give a
pair `(r₁, r₂)` with property `PB` -/
lemma exists_PB (β : ℝ) (η : Fin 4 → (ZMod (p ^ j))ˣ) (hD3 : ¬ D3 p j β η)
    {n m : Fin 4 → ℕ} (hn : n ∈ Sol p j β η) (hm : m ∈ Sol p j β η) (i0 l0 : Fin 4)
    (hdet : (n i0 : ℤ) * m l0 - n l0 * m i0 ≠ 0) : ∃ r1 r2 : Fin 4 → ℤ, PB p j β η r1 r2 := by
  have hind := pair_indep n m i0 l0 hdet
  set V := Submodule.span ℚ (Set.range ![toQ n, toQ m])
  have hsolV : ∀ x ∈ Sol p j β η, toQ x ∈ V := fun x hx =>
    mem_span_of_not_D3 p j hD3 hn hm hind hx
  set L := AddSubgroup.closure (toZ '' (Sol p j β η : Set (Fin 4 → ℕ)))
  have hL : ∀ z ∈ L, (fun k => (z k : ℚ)) ∈ V ∧
      ∑ k, (η k : ZMod (p ^ j)) * (z k : ZMod (p ^ j)) = 0 := by
    intro z hz
    induction hz using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨y, hy, rfl⟩ := hx
      refine ⟨?_, ?_⟩
      · have := hsolV y hy
        convert this using 1
        funext k; simp [toQ, toZ]
      · have := ((mem_Sol p j).mp hy).2
        simpa [toZ] using this
    | zero =>
      refine ⟨?_, by simp⟩
      convert V.zero_mem using 1
    | add x y _ _ hx hy =>
      refine ⟨?_, ?_⟩
      · have := V.add_mem hx.1 hy.1
        convert this using 1
        funext k; simp
      · simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib, hx.2, hy.2,
          add_zero]
    | neg x _ hx =>
      refine ⟨?_, ?_⟩
      · have := V.neg_mem hx.1
        convert this using 1
        funext k; simp
      · simp only [Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib, hx.2, neg_zero]
  set π0 : (Fin 4 → ℤ) →+ ℤ × ℤ :=
    { toFun := fun z => (z i0, z l0), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hinj : ∀ z ∈ L, π0 z = 0 → z = 0 := by
    intro z hz h0
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp (hL z hz).1
    rw [Fin.sum_univ_two] at hc
    have e1 := congrFun hc i0
    have e2 := congrFun hc l0
    have z1 : z i0 = 0 := congrArg Prod.fst h0
    have z2 : z l0 = 0 := congrArg Prod.snd h0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, toQ, z1, z2, Int.cast_zero] at e1 e2
    have hd : ((n i0 : ℚ) * m l0 - n l0 * m i0) ≠ 0 := by exact_mod_cast hdet
    have hc0 : c 0 = 0 := by
      have : c 0 * ((n i0 : ℚ) * m l0 - n l0 * m i0) = 0 := by
        linear_combination (m l0 : ℚ) * e1 - (m i0 : ℚ) * e2
      exact (mul_eq_zero.mp this).resolve_right hd
    have hc1 : c 1 = 0 := by
      have : c 1 * ((n i0 : ℚ) * m l0 - n l0 * m i0) = 0 := by
        linear_combination (n i0 : ℚ) * e2 - (n l0 : ℚ) * e1
      exact (mul_eq_zero.mp this).resolve_right hd
    rw [hc0, hc1, zero_smul, zero_smul, add_zero] at hc
    funext k
    have := congrFun hc k
    simp only [Pi.zero_apply] at this
    exact_mod_cast this.symm
  set Λ0 := L.map π0
  have hnL : toZ n ∈ L := AddSubgroup.subset_closure ⟨n, hn, rfl⟩
  have hmL : toZ m ∈ L := AddSubgroup.subset_closure ⟨m, hm, rfl⟩
  have hdet2 : LatAux.det2 (π0 (toZ n)) (π0 (toZ m)) ≠ 0 := by
    simpa [LatAux.det2, π0, toZ] using hdet
  have hfin : Λ0.FiniteIndex := by
    set K := AddSubgroup.zmultiples (π0 (toZ n)) ⊔ AddSubgroup.zmultiples (π0 (toZ m))
    have hK : K.index = (LatAux.det2 (π0 (toZ n)) (π0 (toZ m))).natAbs := by
      refine index_of_pair K _ _ (AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples _))
        (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _)) hdet2 fun x hx => ?_
      obtain ⟨y, hy, z, hz, rfl⟩ := AddSubgroup.mem_sup.mp hx
      obtain ⟨a, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
      obtain ⟨b, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
      exact ⟨a, b, rfl⟩
    have hKle : K ≤ Λ0 := sup_le
      (AddSubgroup.zmultiples_le_of_mem (AddSubgroup.mem_map_of_mem π0 hnL))
      (AddSubgroup.zmultiples_le_of_mem (AddSubgroup.mem_map_of_mem π0 hmL))
    refine ⟨fun h0 => ?_⟩
    have := AddSubgroup.index_dvd_of_le hKle
    rw [h0, zero_dvd_iff, hK] at this
    exact hdet2 (Int.natAbs_eq_zero.mp this)
  obtain ⟨v, hv, hv0, hmin⟩ := LatAux.exists_shortest Λ0
  have hprim := LatAux.shortest_prim Λ0 hv hv0 hmin
  obtain ⟨-, w, hw, hvw⟩ := LatAux.line_structure Λ0 hv0 hv hprim
  obtain ⟨r1, hr1, hr1v⟩ := AddSubgroup.mem_map.mp hv
  obtain ⟨r2, hr2, hr2w⟩ := AddSubgroup.mem_map.mp hw
  refine ⟨r1, r2, (hL r1 hr1).2, (hL r2 hr2).2, fun x hx => ?_⟩
  have hxL : toZ x ∈ L := AddSubgroup.subset_closure ⟨x, hx, rfl⟩
  obtain ⟨a, b, hab⟩ := LatAux.repr_of_mem Λ0 hv hw hv0 hprim hvw
    (AddSubgroup.mem_map_of_mem π0 hxL)
  refine ⟨a, b, ?_⟩
  have hz : toZ x - (a • r1 + b • r2) ∈ L :=
    L.sub_mem hxL (L.add_mem (L.zsmul_mem hr1 a) (L.zsmul_mem hr2 b))
  have := hinj _ hz (by rw [map_sub, map_add, map_zsmul, map_zsmul, hr1v, hr2w, hab, sub_self])
  exact sub_eq_zero.mp this

/-- the `2 × 2` minors of the pair `(r₁, r₂)` -/
def Dm (r1 r2 : Fin 4 → ℤ) (i l : Fin 4) : ℤ := r1 i * r2 l - r1 l * r2 i

lemma Dm_swap (r1 r2 : Fin 4 → ℤ) (i l : Fin 4) : Dm r1 r2 l i = - Dm r1 r2 i l := by
  unfold Dm; ring

/-- **(P0)** `Σ_k η_k D_{kl} ≡ 0 (q)` -/
lemma sum_Dm {β : ℝ} {η : Fin 4 → (ZMod (p ^ j))ˣ} {r1 r2 : Fin 4 → ℤ} (h : PB p j β η r1 r2)
    (l : Fin 4) : ∑ k, (η k : ZMod (p ^ j)) * ((Dm r1 r2 k l : ℤ) : ZMod (p ^ j)) = 0 := by
  obtain ⟨h1, h2, -⟩ := h
  have : ∑ k, (η k : ZMod (p ^ j)) * ((Dm r1 r2 k l : ℤ) : ZMod (p ^ j)) =
      (r2 l : ZMod (p ^ j)) * ∑ k, (η k : ZMod (p ^ j)) * (r1 k : ZMod (p ^ j)) -
        (r1 l : ZMod (p ^ j)) * ∑ k, (η k : ZMod (p ^ j)) * (r2 k : ZMod (p ^ j)) := by
    simp only [Dm, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast; ring
  rw [this, h1, h2]; ring

/-- **(P2)** no column vanishes -/
lemma col_ne_zero {β : ℝ} {η : Fin 4 → (ZMod (p ^ j))ˣ} {r1 r2 : Fin 4 → ℤ} (h : PB p j β η r1 r2)
    {n : Fin 4 → ℕ} (hn : n ∈ Sol p j β η) (k : Fin 4) : r1 k ≠ 0 ∨ r2 k ≠ 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨a, b, hab⟩ := h.2.2 n hn
  have := congrFun hab k
  simp only [toZ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hc.1, hc.2, mul_zero, add_zero] at this
  have := (Sol_bound p j hn k).1
  omega

lemma fin4_cover : ∀ a b c d k : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    k = a ∨ k = b ∨ k = c ∨ k = d := by decide

/-- **(P3)** no three columns are proportional (else a nonzero solution supported on one
coordinate would be smaller than `q`) -/
lemma not_three_prop {β : ℝ} {η : Fin 4 → (ZMod (p ^ j))ˣ} {r1 r2 : Fin 4 → ℤ}
    (h : PB p j β η r1 r2) {n m : Fin 4 → ℕ} (hn : n ∈ Sol p j β η) (hm : m ∈ Sol p j β η)
    {i0 l0 : Fin 4} (hdet : (n i0 : ℤ) * m l0 - n l0 * m i0 ≠ 0)
    (hZ : Zpar p β ^ 2 < (p : ℝ) ^ j)
    (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) (h1 : Dm r1 r2 a b = 0) (h2 : Dm r1 r2 a c = 0) : False := by
  obtain ⟨a1, b1, e1⟩ := h.2.2 n hn
  obtain ⟨a2, b2, e2⟩ := h.2.2 m hm
  set x : Fin 4 → ℤ := (m a : ℤ) • toZ n - (n a : ℤ) • toZ m
  set α := (m a : ℤ) * a1 - n a * a2
  set β' := (m a : ℤ) * b1 - n a * b2
  have hx : ∀ k, x k = α * r1 k + β' * r2 k := by
    intro k
    have f1 := congrFun e1 k
    have f2 := congrFun e2 k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at f1 f2
    simp only [x, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, f1, f2, α, β']
    ring
  have hxa : x a = 0 := by simp [x, toZ]; ring
  have hcol := col_ne_zero p j h hn a
  -- proportional columns kill the coordinate
  have hkill : ∀ e, Dm r1 r2 a e = 0 → x e = 0 := by
    intro e he
    unfold Dm at he
    have u1 : x e * r1 a = 0 := by
      rw [hx e]; have := hx a; rw [hxa] at this
      linear_combination (r1 e) * this.symm + β' * he
    have u2 : x e * r2 a = 0 := by
      rw [hx e]; have := hx a; rw [hxa] at this
      linear_combination (r2 e) * this.symm - α * he
    rcases hcol with h' | h'
    · exact (mul_eq_zero.mp u1).resolve_right h'
    · exact (mul_eq_zero.mp u2).resolve_right h'
  have hxb := hkill b h1
  have hxc := hkill c h2
  -- the congruence for `x`
  have hcong : ∑ k, (η k : ZMod (p ^ j)) * ((x k : ℤ) : ZMod (p ^ j)) = 0 := by
    have hn' := ((mem_Sol p j).mp hn).2
    have hm' := ((mem_Sol p j).mp hm).2
    have : ∑ k, (η k : ZMod (p ^ j)) * ((x k : ℤ) : ZMod (p ^ j)) =
        (m a : ZMod (p ^ j)) * ∑ k, (η k : ZMod (p ^ j)) * (n k : ZMod (p ^ j)) -
          (n a : ZMod (p ^ j)) * ∑ k, (η k : ZMod (p ^ j)) * (m k : ZMod (p ^ j)) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [x, toZ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
    rw [this, hn', hm']; ring
  have hcover := fin4_cover a b c d
  have hsum : ∑ k, (η k : ZMod (p ^ j)) * ((x k : ℤ) : ZMod (p ^ j)) =
      (η d : ZMod (p ^ j)) * ((x d : ℤ) : ZMod (p ^ j)) := by
    rw [Finset.sum_eq_single d]
    · intro k _ hk
      rcases hcover k hab hac had hbc hbd hcd with rfl | rfl | rfl | rfl
      · rw [hxa]; simp
      · rw [hxb]; simp
      · rw [hxc]; simp
      · exact absurd rfl hk
    · simp
  rw [hsum] at hcong
  have hxd0 : ((x d : ℤ) : ZMod (p ^ j)) = 0 := (η d).isUnit.mul_right_eq_zero.mp hcong
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hxd0
  -- `|x_d| ≤ Z² < q`
  have hbnd : |((x d : ℤ) : ℝ)| < (p : ℝ) ^ j := by
    have bn := Sol_bound p j hn
    have bm := Sol_bound p j hm
    have hZf : (⌊Zpar p β⌋₊ : ℝ) ≤ Zpar p β := Nat.floor_le (Real.exp_pos _).le
    have e : ((x d : ℤ) : ℝ) = (m a : ℝ) * n d - n a * m d := by simp [x, toZ]
    rw [e, abs_lt]
    have t1 : (m a : ℝ) * n d ≤ Zpar p β ^ 2 := by
      have := (bm a).2; have := (bn d).2
      have h1' : (m a : ℝ) ≤ Zpar p β := le_trans (by exact_mod_cast (bm a).2) hZf
      have h2' : (n d : ℝ) ≤ Zpar p β := le_trans (by exact_mod_cast (bn d).2) hZf
      nlinarith [Nat.cast_nonneg (α := ℝ) (m a), Nat.cast_nonneg (α := ℝ) (n d)]
    have t2 : (n a : ℝ) * m d ≤ Zpar p β ^ 2 := by
      have h1' : (n a : ℝ) ≤ Zpar p β := le_trans (by exact_mod_cast (bn a).2) hZf
      have h2' : (m d : ℝ) ≤ Zpar p β := le_trans (by exact_mod_cast (bm d).2) hZf
      nlinarith [Nat.cast_nonneg (α := ℝ) (n a), Nat.cast_nonneg (α := ℝ) (m d)]
    have t3 : (0 : ℝ) ≤ (m a : ℝ) * n d := by positivity
    have t4 : (0 : ℝ) ≤ (n a : ℝ) * m d := by positivity
    constructor <;> linarith
  have hxd : x d = 0 := by
    by_contra hne
    have := Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr hxd0)
    have h3 : ((p ^ j : ℕ) : ℝ) ≤ |((x d : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast this
    push_cast at h3
    linarith
  -- so `x = 0`, i.e. `n, m` are proportional
  have hx0 : ∀ k, (m a : ℤ) * n k = n a * m k := by
    intro k
    have : x k = 0 := by
      rcases hcover k hab hac had hbc hbd hcd with rfl | rfl | rfl | rfl
      · exact hxa
      · exact hxb
      · exact hxc
      · exact hxd
    simpa [x, toZ, sub_eq_zero] using this
  apply hdet
  have hna : (n a : ℤ) ≠ 0 := by have := (Sol_bound p j hn a).1; omega
  have : (n a : ℤ) * ((n i0 : ℤ) * m l0 - n l0 * m i0) = 0 := by
    have u := hx0 l0; have v := hx0 i0
    linear_combination (n i0 : ℤ) * u.symm - (n l0 : ℤ) * v.symm
  exact (mul_eq_zero.mp this).resolve_left hna

/-- a partition of the positions into two pairs, both with nonzero minor, one of them `> p^B` -/
def GoodPart (B : ℝ) (r1 r2 : Fin 4 → ℤ) : Prop :=
  ∃ i l m r : Fin 4, i ≠ l ∧ i ≠ m ∧ i ≠ r ∧ l ≠ m ∧ l ≠ r ∧ m ≠ r ∧
    Dm r1 r2 i l ≠ 0 ∧ Dm r1 r2 m r ≠ 0 ∧ (p : ℝ) ^ B < |((Dm r1 r2 i l : ℤ) : ℝ)|

lemma exists_compl : ∀ a b : Fin 4, a ≠ b → ∃ c d : Fin 4,
    a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ c < d := by decide

/-- **(bad plane)** with no close pair and no good partition, all six minors are nonzero -/
lemma all_Dm_ne_zero (B : ℝ) {β : ℝ} {η : Fin 4 → (ZMod (p ^ j))ˣ} {r1 r2 : Fin 4 → ℤ}
    (h : PB p j β η r1 r2) {n m : Fin 4 → ℕ} (hn : n ∈ Sol p j β η) (hm : m ∈ Sol p j β η)
    {i0 l0 : Fin 4} (hdet : (n i0 : ℤ) * m l0 - n l0 * m i0 ≠ 0)
    (hZ : Zpar p β ^ 2 < (p : ℝ) ^ j) (hB : (p : ℝ) ^ B < (p : ℝ) ^ (j - j / 2))
    (hNC : NC p j B η) (hbad : ¬ GoodPart p B r1 r2) (a b : Fin 4) (hab : a ≠ b) :
    Dm r1 r2 a b ≠ 0 := by
  intro h0
  obtain ⟨c, d, hac, had, hbc, hbd, hcd, hlt⟩ := exists_compl a b hab
  have T := not_three_prop p j h hn hm hdet hZ
  have hac' : Dm r1 r2 a c ≠ 0 := fun h1 => T a b c d hab hac had hbc hbd hcd h0 h1
  have had' : Dm r1 r2 a d ≠ 0 := fun h1 => T a b d c hab had hac hbd hbc hcd.symm h0 h1
  have h0' : Dm r1 r2 b a = 0 := by rw [Dm_swap, h0, neg_zero]
  have hbc' : Dm r1 r2 b c ≠ 0 := fun h1 => T b a c d hab.symm hbc hbd hac had hcd h0' h1
  have hbd' : Dm r1 r2 b d ≠ 0 := fun h1 => T b a d c hab.symm hbd hbc had hac hcd.symm h0' h1
  -- the bad partitions bound the minors
  have hsmall : ∀ i l m r : Fin 4, i ≠ l → i ≠ m → i ≠ r → l ≠ m → l ≠ r → m ≠ r →
      Dm r1 r2 i l ≠ 0 → Dm r1 r2 m r ≠ 0 → |((Dm r1 r2 i l : ℤ) : ℝ)| ≤ (p : ℝ) ^ B := by
    intro i l m r h1 h2 h3 h4 h5 h6 h7 h8
    by_contra hc
    exact hbad ⟨i, l, m, r, h1, h2, h3, h4, h5, h6, h7, h8, lt_of_not_ge hc⟩
  have sca : |((Dm r1 r2 c a : ℤ) : ℝ)| ≤ (p : ℝ) ^ B := by
    rw [Dm_swap, Int.cast_neg, abs_neg]
    exact hsmall a c b d hac hab had hbc.symm hcd hbd hac' hbd'
  have sda : |((Dm r1 r2 d a : ℤ) : ℝ)| ≤ (p : ℝ) ^ B := by
    rw [Dm_swap, Int.cast_neg, abs_neg]
    exact hsmall a d b c had hab hac hbd.symm hcd.symm hbc had' hbc'
  -- the relation `η_c D_{ca} + η_d D_{da} ≡ 0`
  have hrel := sum_Dm p j h a
  have hcover := fun k => fin4_cover a b c d k hab hac had hbc hbd hcd
  have hsum : ∑ k, (η k : ZMod (p ^ j)) * ((Dm r1 r2 k a : ℤ) : ZMod (p ^ j)) =
      (η c : ZMod (p ^ j)) * ((Dm r1 r2 c a : ℤ) : ZMod (p ^ j)) +
        (η d : ZMod (p ^ j)) * ((Dm r1 r2 d a : ℤ) : ZMod (p ^ j)) := by
    rw [← Finset.sum_pair (f := fun k => (η k : ZMod (p ^ j)) * ((Dm r1 r2 k a : ℤ) : ZMod (p ^ j)))
      hcd]
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rcases hcover k with rfl | rfl | rfl | rfl
    · simp [Dm]
    · rw [h0']; simp
    · exact absurd rfl hk.1
    · exact absurd rfl hk.2
  rw [hsum] at hrel
  have hca0 : Dm r1 r2 c a ≠ 0 := by rw [Dm_swap]; exact neg_ne_zero.mpr hac'
  have hda0 : Dm r1 r2 d a ≠ 0 := by rw [Dm_swap]; exact neg_ne_zero.mpr had'
  have hrr := ratio_rep p j (η c) (η d) (Dm r1 r2 c a) (-Dm r1 r2 d a) hca0 (neg_ne_zero.mpr hda0)
    _ sca (by rw [Int.cast_neg, abs_neg]; exact sda) hB
    (by push_cast; linear_combination hrel)
  have hcl : Cl p j B (η c) (η d) := Or.inr hrr
  exact hNC (c, d) (by simp [PR, hlt]) hcl

/-- with no good partition and all minors nonzero, all minors are `≤ p^B` -/
lemma all_Dm_small (B : ℝ) {r1 r2 : Fin 4 → ℤ} (hbad : ¬ GoodPart p B r1 r2)
    (hnz : ∀ a b : Fin 4, a ≠ b → Dm r1 r2 a b ≠ 0) (a b : Fin 4) (hab : a ≠ b) :
    |((Dm r1 r2 a b : ℤ) : ℝ)| ≤ (p : ℝ) ^ B := by
  obtain ⟨c, d, hac, had, hbc, hbd, hcd, -⟩ := exists_compl a b hab
  by_contra hc
  exact hbad ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hnz a b hab, hnz c d hcd, lt_of_not_ge hc⟩

/-- the elements counted by Lemma 3 -/
noncomputable def SpanSet (B : ℝ) (x : (ZMod (p ^ j))ˣ) : Finset (ZMod (p ^ j))ˣ :=
  Finset.univ.filter (fun z : (ZMod (p ^ j))ˣ => z ∈ Delta p j ∧
    ∃ a b d : ℤ, (d : ZMod (p ^ j)) * (z : ZMod (p ^ j)) = a + b * (x : ZMod (p ^ j)) ∧ 0 < |d| ∧
      (|d| : ℝ) ≤ (p : ℝ) ^ B ∧ (|a| : ℝ) ≤ (p : ℝ) ^ B ∧ (|b| : ℝ) ≤ (p : ℝ) ^ B)

/-- **(bad plane ⟹ Lemma 3)** `η_l/η_0 ∈ SpanSet(η_1/η_0)` for `l = 2, 3` -/
lemma bad_rep (B : ℝ) {β : ℝ} {η : Fin 4 → (ZMod (p ^ j))ˣ} {r1 r2 : Fin 4 → ℤ}
    (h : PB p j β η r1 r2) (hΔ : ∀ k, η k ∈ Delta p j)
    (hnz : ∀ a b : Fin 4, a ≠ b → Dm r1 r2 a b ≠ 0)
    (hsm : ∀ a b : Fin 4, a ≠ b → |((Dm r1 r2 a b : ℤ) : ℝ)| ≤ (p : ℝ) ^ B)
    (l l' : Fin 4) (hl : l = 2 ∧ l' = 3 ∨ l = 3 ∧ l' = 2) :
    η l * (η 0)⁻¹ ∈ SpanSet p j B (η 1 * (η 0)⁻¹) := by
  have hrel := sum_Dm p j h l'
  rw [Fin.sum_univ_four] at hrel
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, mul_mem (hΔ l) (inv_mem (hΔ 0)),
    -Dm r1 r2 0 l', -Dm r1 r2 1 l', Dm r1 r2 l l', ?_, ?_, hsm _ _ ?_, ?_, ?_⟩
  · have hinv : (η 0 : ZMod (p ^ j)) * ((η 0)⁻¹ : (ZMod (p ^ j))ˣ) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    simp only [Units.val_mul]
    rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h33 : Dm r1 r2 3 3 = 0 := by simp [Dm]
      rw [h33] at hrel
      push_cast at hrel ⊢
      linear_combination (((η 0)⁻¹ : (ZMod (p ^ j))ˣ) : ZMod (p ^ j)) * hrel -
        ((Dm r1 r2 0 3 : ℤ) : ZMod (p ^ j)) * hinv
    · have h22 : Dm r1 r2 2 2 = 0 := by simp [Dm]
      rw [h22] at hrel
      push_cast at hrel ⊢
      linear_combination (((η 0)⁻¹ : (ZMod (p ^ j))ˣ) : ZMod (p ^ j)) * hrel -
        ((Dm r1 r2 0 2 : ℤ) : ZMod (p ^ j)) * hinv
  · exact abs_pos.mpr (hnz _ _ (by rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide))
  · rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · rw [Int.cast_neg, abs_neg]; exact hsm _ _ (by rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
  · rw [Int.cast_neg, abs_neg]; exact hsm _ _ (by rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)

/-- **(bad count)** if every `SpanSet(x)`, `x ∈ Δ`, has at most `Cs` elements, at most
`(p-1)² Cs²` tuples have `η_2/η_0, η_3/η_0 ∈ SpanSet(η_1/η_0)` -/
lemma bad_count (B Cs : ℝ) (hCs : 0 ≤ Cs) (hj : 2 ≤ j)
    (hS : ∀ x ∈ Delta p j, ((SpanSet p j B x).card : ℝ) ≤ Cs) :
    (((T4 p j).filter (fun η => η 2 * (η 0)⁻¹ ∈ SpanSet p j B (η 1 * (η 0)⁻¹) ∧
      η 3 * (η 0)⁻¹ ∈ SpanSet p j B (η 1 * (η 0)⁻¹))).card : ℝ) ≤ ((p : ℝ) - 1) ^ 2 * Cs ^ 2 := by
  rw [card_filter_T4, sum_T4]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  have hΔ : ∀ a ∈ Ds p j, a ∈ Delta p j := fun a h => by simpa [Ds] using h
  have hinner : ∀ a ∈ Ds p j, ∀ b ∈ Ds p j,
      (∑ c ∈ Ds p j, if c * a⁻¹ ∈ SpanSet p j B (b * a⁻¹) then (1 : ℝ) else 0) ≤ Cs := by
    intro a ha b hb
    rw [Finset.sum_boole]
    refine le_trans ?_ (hS _ (mul_mem (hΔ b hb) (inv_mem (hΔ a ha))))
    exact_mod_cast Finset.card_le_card_of_injOn (fun c => c * a⁻¹)
      (fun c hc => (Finset.mem_filter.mp hc).2) (fun c _ c' _ h => mul_right_cancel h)
  have e : ∀ a b c d : (ZMod (p ^ j))ˣ,
      (if c * a⁻¹ ∈ SpanSet p j B (b * a⁻¹) ∧ d * a⁻¹ ∈ SpanSet p j B (b * a⁻¹) then (1 : ℝ) else 0)
        = (if c * a⁻¹ ∈ SpanSet p j B (b * a⁻¹) then (1 : ℝ) else 0) *
          (if d * a⁻¹ ∈ SpanSet p j B (b * a⁻¹) then (1 : ℝ) else 0) := by
    intro a b c d; split_ifs <;> simp_all
  simp_rw [e, ← Finset.mul_sum, ← Finset.sum_mul]
  have h0 : ∀ a b, 0 ≤ ∑ c ∈ Ds p j, if c * a⁻¹ ∈ SpanSet p j B (b * a⁻¹) then (1 : ℝ) else 0 :=
    fun a b => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  calc ∑ a ∈ Ds p j, ∑ b ∈ Ds p j,
        (∑ c ∈ Ds p j, if c * a⁻¹ ∈ SpanSet p j B (b * a⁻¹) then (1 : ℝ) else 0) *
          (∑ d ∈ Ds p j, if d * a⁻¹ ∈ SpanSet p j B (b * a⁻¹) then (1 : ℝ) else 0)
      ≤ ∑ _a ∈ Ds p j, ∑ _b ∈ Ds p j, Cs * Cs :=
        Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb =>
          mul_le_mul (hinner a ha b hb) (hinner a ha b hb) (h0 a b) hCs
    _ = _ := by
        rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, card_Ds p j (by omega)]
        ring

/-- **(fourth moment)** `Σ_{a ≤ X} |λ_f(a)|⁴ ≤ C₁⁴ X (1 + log X)^{255}` from `|λ_f(a)| ≤ C₁ d(a)²` -/
lemma lam_fourth_sum {M : ℕ} [NeZero M] (F : Newform M 2) (C₁ : ℝ) (hC₁ : 0 ≤ C₁)
    (hlam : ∀ n : ℕ, 1 ≤ n → ‖lam F n‖ ≤ C₁ * (n.divisors.card : ℝ) ^ 2) (X : ℝ) (hX : 1 ≤ X) :
    ∑ a ∈ Finset.Icc 1 ⌊X⌋₊, ‖lam F a‖ ^ 4 ≤ C₁ ^ 4 * (X * (1 + Real.log X) ^ 255) := by
  have hI : Finset.Icc 1 ⌊X⌋₊ = Finset.Ioc 0 ⌊X⌋₊ := by
    ext a; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [hI]
  have hz := ArithmeticFunction.sum_Ioc_zeta_pow_le_mul_one_add_log_pow (2 ^ 8) hX
  have hpt : ∀ a ∈ Finset.Ioc 0 ⌊X⌋₊, ‖lam F a‖ ^ 4 ≤
      C₁ ^ 4 * (((ArithmeticFunction.zeta ^ 2 ^ 8 : ArithmeticFunction ℕ) a : ℕ) : ℝ) := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Ioc.mp ha).1
    have h1 : ‖lam F a‖ ^ 4 ≤ (C₁ * (a.divisors.card : ℝ) ^ 2) ^ 4 :=
      pow_le_pow_left₀ (norm_nonneg _) (hlam a ha1) 4
    have h2 : ((a.divisors.card : ℝ) ^ 8) ≤
        (((ArithmeticFunction.zeta ^ 2 ^ 8 : ArithmeticFunction ℕ) a : ℕ) : ℝ) := by
      exact_mod_cast ArithmeticFunction.card_divisors_pow_le_zeta_pow 8 (by omega)
    calc ‖lam F a‖ ^ 4 ≤ (C₁ * (a.divisors.card : ℝ) ^ 2) ^ 4 := h1
      _ = C₁ ^ 4 * (a.divisors.card : ℝ) ^ 8 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  calc ∑ a ∈ Finset.Ioc 0 ⌊X⌋₊, ‖lam F a‖ ^ 4
      ≤ ∑ a ∈ Finset.Ioc 0 ⌊X⌋₊, C₁ ^ 4 *
          (((ArithmeticFunction.zeta ^ 2 ^ 8 : ArithmeticFunction ℕ) a : ℕ) : ℝ) :=
        Finset.sum_le_sum hpt
    _ = C₁ ^ 4 * ∑ a ∈ Finset.Ioc 0 ⌊X⌋₊,
          (((ArithmeticFunction.zeta ^ 2 ^ 8 : ArithmeticFunction ℕ) a : ℕ) : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ C₁ ^ 4 * (X * (1 + Real.log X) ^ (2 ^ 8 - 1)) :=
        mul_le_mul_of_nonneg_left hz (by positivity)
    _ = _ := by norm_num

/-- the projection to the coordinates `(i, l)` -/
def proj (i l : Fin 4) (x : Fin 4 → ℤ) : ℤ × ℤ := (x i, x l)

/-- the solutions in the dyadic box `κ` -/
noncomputable def SolB (β : ℝ) (η : Fin 4 → (ZMod (p ^ j))ˣ) (κ : Fin 4 → ℕ) :
    Finset (Fin 4 → ℕ) :=
  (Sol p j β η).filter (fun n => ∀ k, Nat.log 2 (n k) = κ k)

lemma box_bounds {β : ℝ} {η : Fin 4 → (ZMod (p ^ j))ˣ} {κ : Fin 4 → ℕ} {n : Fin 4 → ℕ}
    (hn : n ∈ SolB p j β η κ) (k : Fin 4) : 2 ^ (κ k) ≤ n k ∧ n k < 2 ^ (κ k + 1) := by
  obtain ⟨hs, hk⟩ := Finset.mem_filter.mp hn
  have h1 := (Sol_bound p j hs k).1
  rw [← hk k]
  exact ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) _⟩

lemma minor_comb (r1 r2 : Fin 4 → ℤ) (a b c d : ℤ) (i l : Fin 4) :
    (a • r1 + b • r2) i * (c • r1 + d • r2) l - (a • r1 + b • r2) l * (c • r1 + d • r2) i =
      (a * d - b * c) * Dm r1 r2 i l := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Dm]; ring

/-- **(box count)** in a box spanned by two independent solutions, the solutions number at most
`C · U_i U_l / |D_il|` (second assertion of `lattice_count`) -/
lemma box_count (Clc : ℝ) (hLC : ∀ Λ : AddSubgroup (ℤ × ℤ), Λ.FiniteIndex → ∀ y₁ y₂ U₁ U₂ : ℝ,
      0 ≤ U₁ → 0 ≤ U₂ → ((∃ v ∈ Λ, ∃ w ∈ Λ, v.1 * w.2 - v.2 * w.1 ≠ 0 ∧ |(v.1 : ℝ)| ≤ 2 * U₁ ∧
        |(v.2 : ℝ)| ≤ 2 * U₂ ∧ |(w.1 : ℝ)| ≤ 2 * U₁ ∧ |(w.2 : ℝ)| ≤ 2 * U₂) →
          (rectCount Λ y₁ y₂ U₁ U₂ : ℝ) ≤ Clc * (U₁ * U₂ / Λ.index)))
    {β : ℝ} {η : Fin 4 → (ZMod (p ^ j))ˣ} {r1 r2 : Fin 4 → ℤ} (h : PB p j β η r1 r2)
    (i l : Fin 4) (hD : Dm r1 r2 i l ≠ 0) (κ : Fin 4 → ℕ) {n' m' : Fin 4 → ℕ}
    (hn' : n' ∈ Sol p j β η) (hm' : m' ∈ Sol p j β η)
    (hbn : ∀ k, n' k < 2 ^ (κ k + 1)) (hbm : ∀ k, m' k < 2 ^ (κ k + 1)) {i0 l0 : Fin 4}
    (hdet0 : (n' i0 : ℤ) * m' l0 - n' l0 * m' i0 ≠ 0) :
    ((SolB p j β η κ).card : ℝ) ≤
      Clc * ((2 : ℝ) ^ (κ i) * (2 : ℝ) ^ (κ l) / |((Dm r1 r2 i l : ℤ) : ℝ)|) := by
  set Λ := AddSubgroup.zmultiples (proj i l r1) ⊔ AddSubgroup.zmultiples (proj i l r2)
  have hspan : ∀ x ∈ Λ, ∃ a b : ℤ, x = a • proj i l r1 + b • proj i l r2 := by
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := AddSubgroup.mem_sup.mp hx
    obtain ⟨a, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
    obtain ⟨b, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
    exact ⟨a, b, rfl⟩
  have hdet2 : LatAux.det2 (proj i l r1) (proj i l r2) = Dm r1 r2 i l := by
    simp [LatAux.det2, proj, Dm]
  have hidx : Λ.index = (Dm r1 r2 i l).natAbs := by
    rw [← hdet2]
    exact index_of_pair Λ _ _ (AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples _))
      (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _)) (by rw [hdet2]; exact hD) hspan
  have hfin : Λ.FiniteIndex := ⟨by rw [hidx]; exact Int.natAbs_ne_zero.mpr hD⟩
  have hmemΛ : ∀ x ∈ Sol p j β η, proj i l (toZ x) ∈ Λ := by
    intro x hx
    obtain ⟨a, b, hab⟩ := h.2.2 x hx
    rw [hab]
    exact Λ.add_mem (Λ.zsmul_mem (AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples _)) a)
      (Λ.zsmul_mem (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _)) b)
  -- injectivity of the projection on the solutions
  have hinj : Set.InjOn (fun x => proj i l (toZ x)) (Sol p j β η : Set (Fin 4 → ℕ)) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe] at hx hy
    obtain ⟨a, b, hab⟩ := h.2.2 x hx
    obtain ⟨c, d, hcd⟩ := h.2.2 y hy
    simp only [proj, hab, hcd, Prod.mk.injEq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hxy
    obtain ⟨e1, e2⟩ := hxy
    have hac : (a - c) * Dm r1 r2 i l = 0 := by unfold Dm; linear_combination r2 l * e1 - r2 i * e2
    have hbd : (b - d) * Dm r1 r2 i l = 0 := by unfold Dm; linear_combination r1 i * e2 - r1 l * e1
    have ha : a = c := by have := (mul_eq_zero.mp hac).resolve_right hD; omega
    have hb : b = d := by have := (mul_eq_zero.mp hbd).resolve_right hD; omega
    funext k
    have := congrFun hab k
    have := congrFun hcd k
    simp only [toZ, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
    have : (x k : ℤ) = y k := by rw [‹(x k : ℤ) = _›, ‹(y k : ℤ) = _›, ha, hb]
    exact_mod_cast this
  -- the two independent box vectors
  obtain ⟨a1, b1, e1⟩ := h.2.2 n' hn'
  obtain ⟨a2, b2, e2⟩ := h.2.2 m' hm'
  have hcoef : a1 * b2 - b1 * a2 ≠ 0 := by
    intro h0
    apply hdet0
    have := minor_comb r1 r2 a1 b1 a2 b2 i0 l0
    rw [← e1, ← e2, h0, zero_mul] at this
    simpa [toZ] using this
  have hvw : (proj i l (toZ n')).1 * (proj i l (toZ m')).2 -
      (proj i l (toZ n')).2 * (proj i l (toZ m')).1 ≠ 0 := by
    have := minor_comb r1 r2 a1 b1 a2 b2 i l
    rw [← e1, ← e2] at this
    simp only [proj]
    rw [this]
    exact mul_ne_zero hcoef hD
  have hU : ∀ k, (0 : ℝ) ≤ (2 : ℝ) ^ (κ k) := fun k => by positivity
  have hbox : ∀ (x : Fin 4 → ℕ), (∀ k, x k < 2 ^ (κ k + 1)) → ∀ k,
      |((toZ x k : ℤ) : ℝ)| ≤ 2 * (2 : ℝ) ^ (κ k) := by
    intro x hx k
    simp only [toZ, Int.cast_natCast]
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    have : (x k : ℝ) < (2 : ℝ) ^ (κ k + 1) := by exact_mod_cast hx k
    rw [pow_succ] at this; linarith
  have hrect := hLC Λ hfin (2 ^ (κ i)) (2 ^ (κ l)) (2 ^ (κ i)) (2 ^ (κ l)) (hU i) (hU l)
    ⟨_, hmemΛ n' hn', _, hmemΛ m' hm', hvw, hbox n' hbn i, hbox n' hbn l, hbox m' hbm i,
      hbox m' hbm l⟩
  rw [hidx, Nat.cast_natAbs, Int.cast_abs] at hrect
  refine le_trans ?_ hrect
  -- the solutions of the box inject into the rectangle
  have hsub : ((SolB p j β η κ).image (fun x => proj i l (toZ x)) : Set (ℤ × ℤ)) ⊆
      LatAux.Aset Λ (2 ^ (κ i)) (2 ^ (κ l)) (2 ^ (κ i)) (2 ^ (κ l)) := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    have hxs := (Finset.mem_filter.mp hx).1
    have bi := box_bounds p j hx i
    have bl := box_bounds p j hx l
    refine ⟨hmemΛ x hxs, ?_, ?_, ?_, ?_⟩ <;> simp only [proj, toZ, Int.cast_natCast]
    · exact_mod_cast bi.1
    · have : (x i : ℝ) < (2 : ℝ) ^ (κ i + 1) := by exact_mod_cast bi.2
      rw [pow_succ] at this; linarith
    · exact_mod_cast bl.1
    · have : (x l : ℝ) < (2 : ℝ) ^ (κ l + 1) := by exact_mod_cast bl.2
      rw [pow_succ] at this; linarith
  have hcard : (SolB p j β η κ).card =
      ((SolB p j β η κ).image (fun x => proj i l (toZ x))).card :=
    (Finset.card_image_of_injOn (hinj.mono fun x hx => (Finset.mem_filter.mp hx).1)).symm
  have := Set.ncard_le_ncard hsub (LatAux.Aset_finite Λ _ _ _ _)
  rw [Set.ncard_coe_finset, ← hcard] at this
  exact_mod_cast this

lemma prod_fin4_part {γ : Type*} [CommMonoid γ] (g : Fin 4 → γ) (i l m r : Fin 4) (h1 : i ≠ l)
    (h2 : i ≠ m) (h3 : i ≠ r) (h4 : l ≠ m) (h5 : l ≠ r) (h6 : m ≠ r) :
    ∏ k, g k = (g i * g l) * (g m * g r) := by
  have huniv : (Finset.univ : Finset (Fin 4)) = {i, l, m, r} := by
    ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact fin4_cover i l m r k h1 h2 h3 h4 h5 h6
  rw [huniv, Finset.prod_insert (by simp [h1, h2, h3]), Finset.prod_insert (by simp [h4, h5]),
    Finset.prod_pair h6]
  simp only [mul_assoc]

lemma proj_injOn {β : ℝ} {η : Fin 4 → (ZMod (p ^ j))ˣ} {r1 r2 : Fin 4 → ℤ}
    (h : PB p j β η r1 r2) (i l : Fin 4) (hD : Dm r1 r2 i l ≠ 0) :
    Set.InjOn (fun x : Fin 4 → ℕ => (x i, x l)) (Sol p j β η : Set (Fin 4 → ℕ)) := by
  intro x hx y hy hxy
  rw [Finset.mem_coe] at hx hy
  obtain ⟨a, b, hab⟩ := h.2.2 x hx
  obtain ⟨c, d, hcd⟩ := h.2.2 y hy
  simp only [Prod.mk.injEq] at hxy
  obtain ⟨e1, e2⟩ := hxy
  have f1 := congrFun hab i; have f2 := congrFun hab l
  have g1 := congrFun hcd i; have g2 := congrFun hcd l
  simp only [toZ, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at f1 f2 g1 g2
  have e1' : (x i : ℤ) = y i := by exact_mod_cast e1
  have e2' : (x l : ℤ) = y l := by exact_mod_cast e2
  have hac : (a - c) * Dm r1 r2 i l = 0 := by
    unfold Dm; linear_combination r2 l * (f1.symm.trans (e1'.trans g1)) -
      r2 i * (f2.symm.trans (e2'.trans g2))
  have hbd : (b - d) * Dm r1 r2 i l = 0 := by
    unfold Dm; linear_combination r1 i * (f2.symm.trans (e2'.trans g2)) -
      r1 l * (f1.symm.trans (e1'.trans g1))
  have ha : a = c := by have := (mul_eq_zero.mp hac).resolve_right hD; omega
  have hb : b = d := by have := (mul_eq_zero.mp hbd).resolve_right hD; omega
  funext k
  have u := congrFun hab k
  have v := congrFun hcd k
  simp only [toZ, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at u v
  have : (x k : ℤ) = y k := by rw [u, v, ha, hb]
  exact_mod_cast this

/-- the sum of `|λ(n_i)|⁴ |λ(n_l)|⁴` over the box solutions, by injectivity of `(n_i, n_l)` -/
lemma sum_pair_fourth {M : ℕ} [NeZero M] (F : Newform M 2) {β : ℝ}
    {η : Fin 4 → (ZMod (p ^ j))ˣ} {r1 r2 : Fin 4 → ℤ} (h : PB p j β η r1 r2) (i l : Fin 4)
    (hD : Dm r1 r2 i l ≠ 0) (κ : Fin 4 → ℕ) :
    ∑ n ∈ SolB p j β η κ, (‖lam F (n i)‖ ^ 2 * ‖lam F (n l)‖ ^ 2) ^ 2 ≤
      (∑ a ∈ Finset.Icc 1 ⌊(2 : ℝ) * 2 ^ (κ i)⌋₊, ‖lam F a‖ ^ 4) *
        (∑ b ∈ Finset.Icc 1 ⌊(2 : ℝ) * 2 ^ (κ l)⌋₊, ‖lam F b‖ ^ 4) := by
  have hinj : Set.InjOn (fun x : Fin 4 → ℕ => (x i, x l)) (SolB p j β η κ : Set (Fin 4 → ℕ)) :=
    (proj_injOn p j h i l hD).mono (fun x hx => (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1)
  have hmem : ∀ x ∈ SolB p j β η κ, (x i, x l) ∈
      Finset.Icc 1 ⌊(2 : ℝ) * 2 ^ (κ i)⌋₊ ×ˢ Finset.Icc 1 ⌊(2 : ℝ) * 2 ^ (κ l)⌋₊ := by
    intro x hx
    have hs := (Finset.mem_filter.mp hx).1
    have bi := box_bounds p j hx i
    have bl := box_bounds p j hx l
    have si := (Sol_bound p j hs i).1
    have sl := (Sol_bound p j hs l).1
    refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨si, Nat.le_floor ?_⟩,
      Finset.mem_Icc.mpr ⟨sl, Nat.le_floor ?_⟩⟩
    · have : (x i : ℝ) < (2 : ℝ) ^ (κ i + 1) := by exact_mod_cast bi.2
      rw [pow_succ] at this; linarith
    · have : (x l : ℝ) < (2 : ℝ) ^ (κ l + 1) := by exact_mod_cast bl.2
      rw [pow_succ] at this; linarith
  have hsub : (SolB p j β η κ).image (fun x : Fin 4 → ℕ => (x i, x l)) ⊆
      Finset.Icc 1 ⌊(2 : ℝ) * 2 ^ (κ i)⌋₊ ×ˢ Finset.Icc 1 ⌊(2 : ℝ) * 2 ^ (κ l)⌋₊ := by
    intro ab hab
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hab
    exact hmem x hx
  calc ∑ n ∈ SolB p j β η κ, (‖lam F (n i)‖ ^ 2 * ‖lam F (n l)‖ ^ 2) ^ 2
      = ∑ ab ∈ (SolB p j β η κ).image (fun x : Fin 4 → ℕ => (x i, x l)),
          (‖lam F ab.1‖ ^ 2 * ‖lam F ab.2‖ ^ 2) ^ 2 :=
        (Finset.sum_image (f := fun ab : ℕ × ℕ => (‖lam F ab.1‖ ^ 2 * ‖lam F ab.2‖ ^ 2) ^ 2)
          (fun x hx y hy hxy => hinj hx hy hxy)).symm
    _ ≤ ∑ ab ∈ Finset.Icc 1 ⌊(2 : ℝ) * 2 ^ (κ i)⌋₊ ×ˢ Finset.Icc 1 ⌊(2 : ℝ) * 2 ^ (κ l)⌋₊,
          (‖lam F ab.1‖ ^ 2 * ‖lam F ab.2‖ ^ 2) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = _ := by
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
        exact Finset.sum_congr rfl fun ab _ => by ring

set_option maxHeartbeats 1000000 in
/-- **(good plane, one box)** two Cauchy–Schwarz steps with the counts and the fourth moment:
`W⁴ ≤ 16 C² C₁¹⁶ (1 + log 2Z)^{1020} / (|D_il| |D_mr|)` -/
lemma good_box_bound {M : ℕ} [NeZero M] (F : Newform M 2) (w : ℝ → ℝ) (hw : IsCutoff w) (β : ℝ)
    (C₁ Clc : ℝ) (hC₁ : 0 ≤ C₁) (hClc : 0 ≤ Clc)
    (hlam : ∀ n : ℕ, 1 ≤ n → ‖lam F n‖ ≤ C₁ * (n.divisors.card : ℝ) ^ 2)
    {η : Fin 4 → (ZMod (p ^ j))ˣ} {r1 r2 : Fin 4 → ℤ} (h : PB p j β η r1 r2)
    (i l m r : Fin 4) (h1 : i ≠ l) (h2 : i ≠ m) (h3 : i ≠ r) (h4 : l ≠ m) (h5 : l ≠ r) (h6 : m ≠ r)
    (hDil : Dm r1 r2 i l ≠ 0) (hDmr : Dm r1 r2 m r ≠ 0) (κ : Fin 4 → ℕ)
    (cil : ((SolB p j β η κ).card : ℝ) ≤
      Clc * ((2 : ℝ) ^ (κ i) * (2 : ℝ) ^ (κ l) / |((Dm r1 r2 i l : ℤ) : ℝ)|))
    (cmr : ((SolB p j β η κ).card : ℝ) ≤
      Clc * ((2 : ℝ) ^ (κ m) * (2 : ℝ) ^ (κ r) / |((Dm r1 r2 m r : ℤ) : ℝ)|)) :
    (∑ n ∈ SolB p j β η κ, ∏ k, ‖cc F w p β (n k)‖) ^ 4 ≤
      16 * Clc ^ 2 * C₁ ^ 16 * (1 + Real.log (2 * Zpar p β)) ^ 1020 /
        (|((Dm r1 r2 i l : ℤ) : ℝ)| * |((Dm r1 r2 m r : ℤ) : ℝ)|) := by
  set D1 := |((Dm r1 r2 i l : ℤ) : ℝ)|
  set D2 := |((Dm r1 r2 m r : ℤ) : ℝ)|
  have hD1 : 0 < D1 := abs_pos.mpr (by exact_mod_cast hDil)
  have hD2 : 0 < D2 := abs_pos.mpr (by exact_mod_cast hDmr)
  rcases (SolB p j β η κ).eq_empty_or_nonempty with he | ⟨n₀, hn₀⟩
  · rw [he, Finset.sum_empty, zero_pow (by norm_num)]; positivity
  set U : Fin 4 → ℝ := fun k => (2 : ℝ) ^ (κ k)
  have hU0 : ∀ k, 0 < U k := fun k => by positivity
  have hUZ : ∀ k, 2 * U k ≤ 2 * Zpar p β := by
    intro k
    have b := box_bounds p j hn₀ k
    have s := (Sol_bound p j (Finset.mem_filter.mp hn₀).1 k).2
    have : U k ≤ Zpar p β := by
      calc U k = ((2 ^ (κ k) : ℕ) : ℝ) := by simp [U]
        _ ≤ (n₀ k : ℝ) := by exact_mod_cast b.1
        _ ≤ (⌊Zpar p β⌋₊ : ℝ) := by exact_mod_cast s
        _ ≤ Zpar p β := Nat.floor_le (Real.exp_pos _).le
    linarith
  set L' := (1 + Real.log (2 * Zpar p β)) ^ 255 with hL'def
  have hL'1 : 1 ≤ L' := by
    have : 0 ≤ Real.log (2 * Zpar p β) := Real.log_nonneg (by
      have := Real.one_le_exp (show 0 ≤ (p : ℝ) ^ β by positivity); unfold Zpar; linarith)
    exact one_le_pow₀ (by linarith)
  -- (e) the fourth moments
  have hM : ∀ k, ∑ a ∈ Finset.Icc 1 ⌊(2 : ℝ) * 2 ^ (κ k)⌋₊, ‖lam F a‖ ^ 4 ≤
      C₁ ^ 4 * (2 * U k) * L' := by
    intro k
    have h2U : (1 : ℝ) ≤ 2 * U k := by
      have : (1 : ℝ) ≤ U k := one_le_pow₀ (by norm_num); linarith
    have hlog0 : 0 ≤ 1 + Real.log (2 * U k) := by
      have := Real.log_nonneg h2U; linarith only [this]
    have hlogle : 1 + Real.log (2 * U k) ≤ 1 + Real.log (2 * Zpar p β) := by
      have := Real.log_le_log (by linarith only [h2U]) (hUZ k); linarith only [this]
    have hpow : (1 + Real.log (2 * U k)) ^ 255 ≤ L' := pow_le_pow_left₀ hlog0 hlogle 255
    have := lam_fourth_sum F C₁ hC₁ hlam (2 * U k) h2U
    calc _ ≤ C₁ ^ 4 * (2 * U k * (1 + Real.log (2 * U k)) ^ 255) := this
      _ ≤ C₁ ^ 4 * (2 * U k * L') :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by linarith only [h2U]))
            (by positivity)
      _ = C₁ ^ 4 * (2 * U k) * L' := by ring
  -- the sums
  set W := ∑ n ∈ SolB p j β η κ, ∏ k, ‖cc F w p β (n k)‖
  set T := ∑ n ∈ SolB p j β η κ, ∏ k, ‖lam F (n k)‖
  set N := ((SolB p j β η κ).card : ℝ)
  set S := ∏ k, Real.sqrt (U k)
  have hS2 : S ^ 2 = ∏ k, U k := by
    rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun k _ => Real.sq_sqrt (hU0 k).le
  have hS0 : 0 < S := Finset.prod_pos fun k _ => Real.sqrt_pos.mpr (hU0 k)
  -- (a) `W S ≤ T`
  have ha : W * S ≤ T := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun n hn => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun k _ => by positivity) fun k _ => ?_
    have hnk := box_bounds p j hn k
    have hUn : U k ≤ n k := by simp only [U]; exact_mod_cast hnk.1
    have hn1 : (0 : ℝ) < n k := lt_of_lt_of_le (hU0 k) hUn
    have hc := norm_cc_le F w p β hw (n k)
    calc ‖cc F w p β (n k)‖ * Real.sqrt (U k) ≤ ‖lam F (n k)‖ / Real.sqrt (n k) * Real.sqrt (n k) :=
          mul_le_mul hc (Real.sqrt_le_sqrt hUn) (Real.sqrt_nonneg _) (by positivity)
      _ = ‖lam F (n k)‖ := div_mul_cancel₀ _ (Real.sqrt_pos.mpr hn1).ne'
  clear_value L'
  -- (b) `T² ≤ N Q₂`
  set Q2 := ∑ n ∈ SolB p j β η κ, ∏ k, ‖lam F (n k)‖ ^ 2
  have hb : T ^ 2 ≤ N * Q2 := by
    have := sq_sum_le_card_mul_sum_sq (s := SolB p j β η κ) (f := fun n => ∏ k, ‖lam F (n k)‖)
    simp only [← Finset.prod_pow] at this
    exact this
  -- (c) `Q₂² ≤ (Σ A²)(Σ B²)`
  set A : (Fin 4 → ℕ) → ℝ := fun n => ‖lam F (n i)‖ ^ 2 * ‖lam F (n l)‖ ^ 2
  set B' : (Fin 4 → ℕ) → ℝ := fun n => ‖lam F (n m)‖ ^ 2 * ‖lam F (n r)‖ ^ 2
  have hQ : Q2 = ∑ n ∈ SolB p j β η κ, A n * B' n :=
    Finset.sum_congr rfl fun n _ => prod_fin4_part (fun k => ‖lam F (n k)‖ ^ 2) i l m r h1 h2 h3 h4 h5 h6
  have hc : Q2 ^ 2 ≤ (∑ n ∈ SolB p j β η κ, A n ^ 2) * (∑ n ∈ SolB p j β η κ, B' n ^ 2) := by
    rw [hQ]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  -- (d) the two projected sums
  have hdA := sum_pair_fourth p j F h i l hDil κ
  have hdB := sum_pair_fourth p j F h m r hDmr κ
  have hA : (∑ n ∈ SolB p j β η κ, A n ^ 2) ≤ (C₁ ^ 4 * (2 * U i) * L') * (C₁ ^ 4 * (2 * U l) * L') :=
    hdA.trans (mul_le_mul (hM i) (hM l) (Finset.sum_nonneg fun _ _ => by positivity) (by positivity))
  have hB : (∑ n ∈ SolB p j β η κ, B' n ^ 2) ≤ (C₁ ^ 4 * (2 * U m) * L') * (C₁ ^ 4 * (2 * U r) * L') :=
    hdB.trans (mul_le_mul (hM m) (hM r) (Finset.sum_nonneg fun _ _ => by positivity) (by positivity))
  -- (f) the count squared
  have hP : ∏ k, U k = (U i * U l) * (U m * U r) := prod_fin4_part U i l m r h1 h2 h3 h4 h5 h6
  have hN0 : 0 ≤ N := by positivity
  have hf : N ^ 2 ≤ Clc ^ 2 * (∏ k, U k) / (D1 * D2) := by
    rw [hP, sq]
    calc N * N ≤ (Clc * (U i * U l / D1)) * (Clc * (U m * U r / D2)) :=
          mul_le_mul cil cmr hN0 (le_trans hN0 cil)
      _ = _ := by field_simp
  -- combine
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => by positivity
  have hQ0 : 0 ≤ Q2 := Finset.sum_nonneg fun _ _ => by positivity
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun _ _ => by positivity
  have hstep : (W * S) ^ 4 ≤ N ^ 2 * Q2 ^ 2 := by
    calc (W * S) ^ 4 ≤ T ^ 4 := pow_le_pow_left₀ (by positivity) ha 4
      _ = (T ^ 2) ^ 2 := by ring
      _ ≤ (N * Q2) ^ 2 := pow_le_pow_left₀ (by positivity) hb 2
      _ = N ^ 2 * Q2 ^ 2 := by ring
  have hQQ : Q2 ^ 2 ≤ C₁ ^ 16 * 16 * (∏ k, U k) * L' ^ 4 := by
    refine hc.trans ((mul_le_mul hA hB (Finset.sum_nonneg fun _ _ => by positivity)
      (by positivity)).trans (le_of_eq ?_))
    rw [hP]; ring
  have hfinal : (W * S) ^ 4 ≤ Clc ^ 2 * (∏ k, U k) / (D1 * D2) * (C₁ ^ 16 * 16 * (∏ k, U k) * L' ^ 4) :=
    hstep.trans (mul_le_mul hf hQQ (by positivity) (by positivity))
  have hPpos : 0 < ∏ k, U k := Finset.prod_pos fun k _ => hU0 k
  have hWS : (W * S) ^ 4 = W ^ 4 * (∏ k, U k) ^ 2 := by rw [mul_pow, ← hS2]; ring
  rw [hWS] at hfinal
  have hL4 : L' ^ 4 = (1 + Real.log (2 * Zpar p β)) ^ 1020 := by rw [hL'def, ← pow_mul]
  rw [hL4] at hfinal
  rw [le_div_iff₀ (by positivity)]
  have e : Clc ^ 2 * (∏ k, U k) / (D1 * D2) *
      (C₁ ^ 16 * 16 * (∏ k, U k) * (1 + Real.log (2 * Zpar p β)) ^ 1020) =
      (16 * Clc ^ 2 * C₁ ^ 16 * (1 + Real.log (2 * Zpar p β)) ^ 1020) / (D1 * D2) * (∏ k, U k) ^ 2 := by
    field_simp
  rw [e] at hfinal
  have := le_of_mul_le_mul_right hfinal (by positivity)
  rw [le_div_iff₀ (by positivity)] at this
  exact this

/-- the tuple has two non-proportional solutions -/
def PL (β : ℝ) (η : Fin 4 → (ZMod (p ^ j))ˣ) : Prop :=
  ∃ n ∈ Sol p j β η, ∃ m ∈ Sol p j β η, ∃ i0 l0 : Fin 4, (n i0 : ℤ) * m l0 - n l0 * m i0 ≠ 0

/-- the bad planes -/
def Bad (B β : ℝ) (η : Fin 4 → (ZMod (p ^ j))ˣ) : Prop :=
  PL p j β η ∧ ∃ r1 r2 : Fin 4 → ℤ, PB p j β η r1 r2 ∧ ¬ GoodPart p B r1 r2

/-- **(one box)** without three independent solutions and outside the bad planes, every box costs
at most the line bound plus the good-plane bound -/
lemma box_bound {M : ℕ} [NeZero M] (F : Newform M 2) (w : ℝ → ℝ) (hw : IsCutoff w) (β : ℝ)
    (hβ : 0 < β) (B C₁ Clc Ccc : ℝ) (hC₁ : 0 ≤ C₁) (hClc : 0 ≤ Clc) (hCcc : 0 ≤ Ccc)
    (hlam : ∀ n : ℕ, 1 ≤ n → ‖lam F n‖ ≤ C₁ * (n.divisors.card : ℝ) ^ 2)
    (hcc : ∀ n : ℕ, 1 ≤ n → ‖cc F w p β n‖ ≤ Ccc * (n : ℝ) ^ (-(3 / 8 : ℝ)))
    (hLC : ∀ Λ : AddSubgroup (ℤ × ℤ), Λ.FiniteIndex → ∀ y₁ y₂ U₁ U₂ : ℝ,
      0 ≤ U₁ → 0 ≤ U₂ → ((∃ v ∈ Λ, ∃ w ∈ Λ, v.1 * w.2 - v.2 * w.1 ≠ 0 ∧ |(v.1 : ℝ)| ≤ 2 * U₁ ∧
        |(v.2 : ℝ)| ≤ 2 * U₂ ∧ |(w.1 : ℝ)| ≤ 2 * U₁ ∧ |(w.2 : ℝ)| ≤ 2 * U₂) →
          (rectCount Λ y₁ y₂ U₁ U₂ : ℝ) ≤ Clc * (U₁ * U₂ / Λ.index)))
    (η : Fin 4 → (ZMod (p ^ j))ˣ) (hD3 : ¬ D3 p j β η) (hBad : ¬ Bad p j B β η)
    (κ : Fin 4 → ℕ) :
    ∑ n ∈ SolB p j β η κ, ∏ k, ‖cc F w p β (n k)‖ ≤
      Ccc ^ 4 * zeta98 * (Ypar p β / 2) ^ (-(3 / 8 : ℝ)) +
        (16 * Clc ^ 2 * C₁ ^ 16 * (1 + Real.log (2 * Zpar p β)) ^ 1020 / (p : ℝ) ^ B) ^ (1 / 4 : ℝ) := by
  have hW0 : 0 ≤ ∑ n ∈ SolB p j β η κ, ∏ k, ‖cc F w p β (n k)‖ :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hA0 : 0 ≤ Ccc ^ 4 * zeta98 * (Ypar p β / 2) ^ (-(3 / 8 : ℝ)) := by
    have : 0 ≤ zeta98 := tsum_nonneg fun t => by positivity
    have : 0 < Ypar p β / 2 := by have := Ypar_pos p β; linarith
    positivity
  have hG0 : 0 ≤ (16 * Clc ^ 2 * C₁ ^ 16 * (1 + Real.log (2 * Zpar p β)) ^ 1020 / (p : ℝ) ^ B) ^
      (1 / 4 : ℝ) := by
    apply Real.rpow_nonneg
    have : 0 ≤ Real.log (2 * Zpar p β) := Real.log_nonneg (by
      have := Real.one_le_exp (show 0 ≤ (p : ℝ) ^ β by positivity); unfold Zpar; linarith)
    positivity
  set S' := (Sol p j β η).filter (fun n => ∀ k, n k < 2 ^ (κ k + 1))
  by_cases hline : ∀ n ∈ S', ∀ m ∈ S', ∀ a b : Fin 4, n a * m b = n b * m a
  · -- the line case
    have hsub : SolB p j β η κ ⊆ S' := fun n hn => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hn).1, fun k => (box_bounds p j hn k).2⟩
    have hY : 0 < Ypar p β / 2 := by have := Ypar_pos p β; linarith
    have hl := line_sum (SolB p j β η κ)
      (fun n hn k => (Sol_bound p j (Finset.mem_filter.mp hn).1 k).1)
      (fun n hn m hm => hline n (hsub hn) m (hsub hm))
      (fun n => ∏ k, ‖cc F w p β (n k)‖) (Ccc ^ 4) (Ypar p β / 2) hY (by positivity)
      (fun n hn => by
        rw [show Ccc ^ 4 * ∏ k, ((n k : ℝ)) ^ (-(3 / 8 : ℝ)) =
          ∏ k, (Ccc * ((n k : ℝ)) ^ (-(3 / 8 : ℝ))) by rw [Finset.prod_mul_distrib]; simp]
        exact Finset.prod_le_prod₀ (fun k _ => norm_nonneg _) fun k _ =>
          hcc (n k) (Sol_bound p j (Finset.mem_filter.mp hn).1 k).1)
      (fun n hn h0 => by
        rw [Fin.prod_univ_four, cc_eq_zero F w p β hβ hw (n 0) h0]; simp)
    exact hl.trans (le_add_of_nonneg_right hG0)
  · -- the plane case
    push Not at hline
    obtain ⟨n', hn', m', hm', i0, l0, hne⟩ := hline
    have hn's := (Finset.mem_filter.mp hn').1
    have hm's := (Finset.mem_filter.mp hm').1
    have hdet0 : (n' i0 : ℤ) * m' l0 - n' l0 * m' i0 ≠ 0 := by
      intro h0; apply hne; have : ((n' i0 * m' l0 : ℕ) : ℤ) = ((n' l0 * m' i0 : ℕ) : ℤ) := by
        push_cast; linarith
      exact_mod_cast this
    obtain ⟨r1, r2, hPB⟩ := exists_PB p j β η hD3 hn's hm's i0 l0 hdet0
    have hgood : GoodPart p B r1 r2 := by
      by_contra hg
      exact hBad ⟨⟨n', hn's, m', hm's, i0, l0, hdet0⟩, r1, r2, hPB, hg⟩
    obtain ⟨i, l, m, r, h1, h2, h3, h4, h5, h6, hDil, hDmr, hbig⟩ := hgood
    have hbn := fun k => (Finset.mem_filter.mp hn').2 k
    have hbm := fun k => (Finset.mem_filter.mp hm').2 k
    have cil := box_count p j Clc hLC hPB i l hDil κ hn's hm's hbn hbm hdet0
    have cmr := box_count p j Clc hLC hPB m r hDmr κ hn's hm's hbn hbm hdet0
    have hg := good_box_bound p j F w hw β C₁ Clc hC₁ hClc hlam hPB i l m r h1 h2 h3 h4 h5 h6
      hDil hDmr κ cil cmr
    -- `|D_il| > p^B`, `|D_mr| ≥ 1`
    have hDmr1 : (1 : ℝ) ≤ |((Dm r1 r2 m r : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hDmr
    have hpB : 0 < (p : ℝ) ^ B := Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
    have hK0 : 0 ≤ 16 * Clc ^ 2 * C₁ ^ 16 * (1 + Real.log (2 * Zpar p β)) ^ 1020 := by
      have : 0 ≤ Real.log (2 * Zpar p β) := Real.log_nonneg (by
        have := Real.one_le_exp (show 0 ≤ (p : ℝ) ^ β by positivity); unfold Zpar; linarith)
      positivity
    have hg' : (∑ n ∈ SolB p j β η κ, ∏ k, ‖cc F w p β (n k)‖) ^ 4 ≤
        16 * Clc ^ 2 * C₁ ^ 16 * (1 + Real.log (2 * Zpar p β)) ^ 1020 / (p : ℝ) ^ B := by
      refine hg.trans (div_le_div_of_nonneg_left hK0 hpB ?_)
      calc (p : ℝ) ^ B ≤ |((Dm r1 r2 i l : ℤ) : ℝ)| * 1 := by rw [mul_one]; exact hbig.le
        _ ≤ _ := mul_le_mul_of_nonneg_left hDmr1 (abs_nonneg _)
    have hroot : ∑ n ∈ SolB p j β η κ, ∏ k, ‖cc F w p β (n k)‖ ≤
        (16 * Clc ^ 2 * C₁ ^ 16 * (1 + Real.log (2 * Zpar p β)) ^ 1020 / (p : ℝ) ^ B) ^
          (1 / 4 : ℝ) := by
      calc ∑ n ∈ SolB p j β η κ, ∏ k, ‖cc F w p β (n k)‖
          = ((∑ n ∈ SolB p j β η κ, ∏ k, ‖cc F w p β (n k)‖) ^ 4) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hW0]; norm_num
        _ ≤ _ := Real.rpow_le_rpow (by positivity) hg' (by norm_num)
    exact hroot.trans (le_add_of_nonneg_left hA0)

lemma tt_eq_Sol {M : ℕ} [NeZero M] (F : Newform M 2) (w : ℝ → ℝ) (β : ℝ)
    (η : Fin 4 → (ZMod (p ^ j))ˣ) :
    tt F w p j β η = ∑ n ∈ Sol p j β η, ∏ k, cc F w p β (n k) := by
  rw [tt_eq, Sol, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  split_ifs <;> simp

/-- **(rest)** a tuple without three independent solutions and outside the bad planes:
`|t(η)| ≤ (#boxes) · (line bound + good-plane bound)` -/
lemma tuple_rest {M : ℕ} [NeZero M] (F : Newform M 2) (w : ℝ → ℝ) (hw : IsCutoff w) (β : ℝ)
    (hβ : 0 < β) (B C₁ Clc Ccc : ℝ) (hC₁ : 0 ≤ C₁) (hClc : 0 ≤ Clc) (hCcc : 0 ≤ Ccc)
    (hlam : ∀ n : ℕ, 1 ≤ n → ‖lam F n‖ ≤ C₁ * (n.divisors.card : ℝ) ^ 2)
    (hcc : ∀ n : ℕ, 1 ≤ n → ‖cc F w p β n‖ ≤ Ccc * (n : ℝ) ^ (-(3 / 8 : ℝ)))
    (hLC : ∀ Λ : AddSubgroup (ℤ × ℤ), Λ.FiniteIndex → ∀ y₁ y₂ U₁ U₂ : ℝ,
      0 ≤ U₁ → 0 ≤ U₂ → ((∃ v ∈ Λ, ∃ w ∈ Λ, v.1 * w.2 - v.2 * w.1 ≠ 0 ∧ |(v.1 : ℝ)| ≤ 2 * U₁ ∧
        |(v.2 : ℝ)| ≤ 2 * U₂ ∧ |(w.1 : ℝ)| ≤ 2 * U₁ ∧ |(w.2 : ℝ)| ≤ 2 * U₂) →
          (rectCount Λ y₁ y₂ U₁ U₂ : ℝ) ≤ Clc * (U₁ * U₂ / Λ.index)))
    (η : Fin 4 → (ZMod (p ^ j))ˣ) (hD3 : ¬ D3 p j β η) (hBad : ¬ Bad p j B β η) :
    ‖tt F w p j β η‖ ≤ ((Nat.log 2 ⌊Zpar p β⌋₊ + 1 : ℕ) : ℝ) ^ 4 *
      (Ccc ^ 4 * zeta98 * (Ypar p β / 2) ^ (-(3 / 8 : ℝ)) +
        (16 * Clc ^ 2 * C₁ ^ 16 * (1 + Real.log (2 * Zpar p β)) ^ 1020 / (p : ℝ) ^ B) ^
          (1 / 4 : ℝ)) := by
  set E := Ccc ^ 4 * zeta98 * (Ypar p β / 2) ^ (-(3 / 8 : ℝ)) +
    (16 * Clc ^ 2 * C₁ ^ 16 * (1 + Real.log (2 * Zpar p β)) ^ 1020 / (p : ℝ) ^ B) ^ (1 / 4 : ℝ)
  set Lz := Nat.log 2 ⌊Zpar p β⌋₊
  set Kset : Finset (Fin 4 → ℕ) := Fintype.piFinset (fun _ => Finset.range (Lz + 1))
  rw [tt_eq_Sol]
  refine (norm_sum_le _ _).trans ?_
  simp_rw [norm_prod]
  have hmaps : ∀ n ∈ Sol p j β η, (fun k => Nat.log 2 (n k)) ∈ Kset := by
    intro n hn
    refine Fintype.mem_piFinset.mpr fun k => Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
    exact Nat.log_mono_right (Sol_bound p j hn k).2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ κ ∈ Kset, ∑ n ∈ (Sol p j β η).filter (fun n => (fun k => Nat.log 2 (n k)) = κ),
      ∏ k, ‖cc F w p β (n k)‖ ≤ E := by
    intro κ _
    have e : (Sol p j β η).filter (fun n => (fun k => Nat.log 2 (n k)) = κ) = SolB p j β η κ := by
      unfold SolB
      exact Finset.filter_congr fun n _ => funext_iff
    rw [e]
    exact box_bound p j F w hw β hβ B C₁ Clc Ccc hC₁ hClc hCcc hlam hcc hLC η hD3 hBad κ
  calc ∑ κ ∈ Kset, ∑ n ∈ (Sol p j β η).filter (fun n => (fun k => Nat.log 2 (n k)) = κ),
        ∏ k, ‖cc F w p β (n k)‖ ≤ ∑ _κ ∈ Kset, E := Finset.sum_le_sum hfib
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Fintype.card_piFinset]
        simp [Kset]

end MuZero.Up4C
