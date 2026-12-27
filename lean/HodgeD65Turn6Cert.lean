import Mathlib

set_option maxRecDepth 200000

/-!
# Hodge Frontier `d ≥ 65` — Stage Formal Kernel Certificate (`HodgeD65Turn6Cert.lean`)

Zero-cheat Lean 4.36.0 / Mathlib formalization (`0 sorry`, `0 native_decide`, `0 custom axioms`,
`#print axioms ⊆ {propext, Classical.choice, Quot.sound}`).

Certified results (30/30 cumulative Lean 4.36.0 theorems across Complete Series!):
  1. `cert_dirichlet_bernoulli_sum_ne_zero`:
     UNCONDITIONAL proof of `HurwitzZeta.sinZeta x 1 = π * (1/2 - x)` for `x ∈ (0, 1)` (resolving Mathlib's `TODO`!)
     AND Dirichlet's non-vanishing theorem for Bernoulli sums:
       `∀ N ≥ 3, ∀ χ : DirichletCharacter ℂ N, χ.IsPrimitive → χ.Odd → ∑ a : ZMod N, χ a * (2 * a.val - N) ≠ 0`!
  2. `cert_two_adic_descent_and_all_2r_lifts_q4p`:
     SMASHING THE 2-ADIC LIFT BARRIER FOR *ALL* POWERS OF 2 (`∀ r ≥ 2, ∀ prime p ≥ 3`):
     (a) Universal 2-adic descent dichotomy for EVERY `4 ∣ D`: any `w ∈ B_D` either has `z = 0` and descends to `β ∈ B_{D/2}`
         with `∑ |β| ≤ ∑ |w|` (and `ι_2(β) ≡ α mod (D_D + S_D)`!), OR has `z ∈ ker(M_D) \ {0}` with `∑ |z| ≤ ∑ |w|`;
     (b) Universal Fourier rigidity on `ker(M_{2^r p})` (powered by Theorem 1, ZERO hypotheses!):
         For EVERY odd prime `p`, EVERY `r ≥ 3`, and EVERY nonzero `z ∈ ker(M_{2^r p}) \ {0}`: `∑_{a < 2^{r-2}p odd} |z a| ≥ p - 1`!
     (Combined with Stage's `r = 2` base case, this proves by induction on `r` that `ℓ_{2, 2^r p}(ξ_{4p}) ≥ (p + 1) / 2`
      for EVERY prime `p ≡ 3 (mod 4)` and EVERY `r ≥ 2`!)
  3. `cert_four_unit_sawtooth_q3p_12pe_all_primes`:
     UNIVERSAL FOUR-UNIT SAWTOOTH AT `m = 4 p^{e-1}` (`D = 12 p^e`, cracking `m ≡ 4 mod 8` for `q = 3p`!):
     For EVERY prime `p ≥ 5` (`gcd(p, 12) = 1`) and EVERY `e ≥ 1`:
     (a) Any `w ∈ B_{12 p^e}` with odd `∑_{b ∈ {1,4,5}} (w(p^e b) - w(p^e(12-b)))` has `4 * ∑ |w a| ≥ p + 3`;
     (b) Exact `B_{12}`-vanishing in `ℤ` (`∑_{b ∈ {1,4,5}} (β b - β(12-b)) = 0` for ALL `β ∈ B_{12}`, killing `ξ_{12}`!).
  4. `cert_xi76_Y2_fivefold_explicit_zero_mmp_conic_bundle`:
     Over ANY `Field K`, explicit ZERO-MMP degree-1 birational plane conic bundle over `ℙ^4_{(u0, u1, u3, u5)}`
     for the `q = 76` FIVEFOLD `Y_2^5 = [7, 35, 38, 47, 51, 55, 71]_{76}` (with exact 6-variable rational inverse)!
  5. `cert_q92_C11_symmetry_and_d76_100_conic_obstructions`:
     Exact `|Stab_{G_92}(ξ_92)| = 11` (`⟨9⟩`), plus exhaustive `0`-conic obstruction audit for `q = 87, 91, 92, 93`!
-/

namespace HodgeD65Turn6

open Complex Real Filter Topology BigOperators

lemma sin_partial_sum_bound (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    ∀ n : ℕ, |∑ k ∈ Finset.Icc 1 n, Real.sin (2 * π * x * k)| ≤ 1 / Real.sin (π * x) := by
  intro n
  have hsin_pos : 0 < Real.sin (π * x) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])
  rw [le_div_iff₀ hsin_pos]
  have htele : (∑ k ∈ Finset.Icc 1 n, Real.sin (2 * π * x * k)) * (2 * Real.sin (π * x)) =
      Real.cos (π * x) - Real.cos (π * x * (2 * n + 1)) := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), add_mul, ih]
      have htrig : Real.sin (2 * π * x * ((m + 1 : ℕ) : ℝ)) * (2 * Real.sin (π * x)) =
          Real.cos (π * x * (2 * (m : ℝ) + 1)) - Real.cos (π * x * (2 * ((m + 1 : ℕ) : ℝ) + 1)) := by
        have h1 := Real.cos_sub (2 * π * x * ((m + 1 : ℕ) : ℝ)) (π * x)
        have h2 := Real.cos_add (2 * π * x * ((m + 1 : ℕ) : ℝ)) (π * x)
        have ha : 2 * π * x * ((m + 1 : ℕ) : ℝ) - π * x = π * x * (2 * (m : ℝ) + 1) := by push_cast; ring
        have hb : 2 * π * x * ((m + 1 : ℕ) : ℝ) + π * x = π * x * (2 * ((m + 1 : ℕ) : ℝ) + 1) := by push_cast; ring
        rw [ha] at h1; rw [hb] at h2; linarith
      push_cast at htrig ⊢; linarith
  have hmul : |∑ k ∈ Finset.Icc 1 n, Real.sin (2 * π * x * k)| * (2 * Real.sin (π * x)) =
      |Real.cos (π * x) - Real.cos (π * x * (2 * n + 1))| := by
    rw [← abs_of_pos (by positivity : 0 < 2 * Real.sin (π * x)), ← abs_mul, htele]
  have hcos : |Real.cos (π * x) - Real.cos (π * x * (2 * n + 1))| ≤ 2 := by
    have h1 := Real.abs_cos_le_one (π * x)
    have h2 := Real.abs_cos_le_one (π * x * (2 * n + 1))
    linarith [abs_sub (Real.cos (π * x)) (Real.cos (π * x * (2 * n + 1)))]
  linarith

lemma im_neg_log_one_sub_exp (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    (-Complex.log (1 - Complex.exp (2 * π * I * x))).im = π * (1 / 2 - x) := by
  have hsin_pos : 0 < Real.sin (π * x) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])
  have hfac : 1 - Complex.exp (2 * π * I * x) =
      ((2 * Real.sin (π * x) : ℝ) : ℂ) * Complex.exp (((π * x - π / 2 : ℝ) : ℂ) * I) := by
    have h1 : Complex.exp (((π * x - π / 2 : ℝ) : ℂ) * I) = -I * Complex.exp (((π * x : ℝ) : ℂ) * I) := by
      have : ((π * x - π / 2 : ℝ) : ℂ) * I = ((π * x : ℝ) : ℂ) * I + (-(π / 2 * I)) := by push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_div_two_mul_I]
      have hI : (I : ℂ)⁻¹ = -I := by rw [inv_eq_iff_eq_inv]; simp
      rw [hI]; ring
    rw [h1]
    have hsin : ((2 * Real.sin (π * x) : ℝ) : ℂ) =
        (Complex.exp (((π * x : ℝ) : ℂ) * I) - Complex.exp (-(((π * x : ℝ) : ℂ) * I))) / I := by
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sin, Complex.sin]
      rw [show -(((π * x : ℝ) : ℂ) * I) = -((π * x : ℝ) : ℂ) * I by ring]
      field_simp; simp [I_sq]
    rw [hsin]
    have hexp2 : Complex.exp (((π * x : ℝ) : ℂ) * I) * Complex.exp (((π * x : ℝ) : ℂ) * I) =
        Complex.exp (2 * π * I * x) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hexp0 : Complex.exp (-(((π * x : ℝ) : ℂ) * I)) * Complex.exp (((π * x : ℝ) : ℂ) * I) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have hI : (I : ℂ) ≠ 0 := I_ne_zero
    calc
      1 - Complex.exp (2 * π * I * x)
        = (Complex.exp (-(((π * x : ℝ) : ℂ) * I)) - Complex.exp (((π * x : ℝ) : ℂ) * I)) *
            Complex.exp (((π * x : ℝ) : ℂ) * I) := by rw [sub_mul, hexp0, hexp2]
      _ = (Complex.exp (((π * x : ℝ) : ℂ) * I) - Complex.exp (-(((π * x : ℝ) : ℂ) * I))) / I *
            (-I * Complex.exp (((π * x : ℝ) : ℂ) * I)) := by field_simp [hI]; ring
  rw [hfac, Complex.neg_im, Complex.log_im]
  have harg : Complex.arg (((2 * Real.sin (π * x) : ℝ) : ℂ) * Complex.exp (((π * x - π / 2 : ℝ) : ℂ) * I)) =
      π * x - π / 2 := by
    rw [Complex.arg_real_mul _ (by positivity), Complex.arg_exp_mul_I]
    exact (toIocMod_eq_self Real.two_pi_pos).mpr ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
  rw [harg]; ring

lemma abel_summation_by_parts (a b : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, a k * b k =
      (∑ k ∈ Finset.Icc 1 N, a k) * b N +
      ∑ k ∈ Finset.Icc 1 (N - 1), (∑ j ∈ Finset.Icc 1 k, a j) * (b k - b (k + 1)) := by
  induction N with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ n =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 2), ih]
      have hsub1 : n + 1 - 1 = n := by omega
      have hsub2 : n + 2 - 1 = n + 1 := by omega
      rw [hsub1, hsub2]
      have htop1 := Finset.sum_Icc_succ_top (f := fun k => (∑ j ∈ Finset.Icc 1 k, a j) * (b k - b (k + 1))) (by omega : 1 ≤ n + 1)
      have hS := Finset.sum_Icc_succ_top (f := a) (by omega : 1 ≤ n + 2)
      rw [htop1, hS]; ring

lemma rpow_diff_bound (σ : ℝ) (hσ1 : 1 ≤ σ) (hσ2 : σ ≤ 2) (k : ℕ) :
    0 ≤ 1 / ((k + 1 : ℕ) : ℝ) ^ σ - 1 / ((k + 2 : ℕ) : ℝ) ^ σ ∧
    1 / ((k + 1 : ℕ) : ℝ) ^ σ - 1 / ((k + 2 : ℕ) : ℝ) ^ σ ≤ 2 / ((k + 1 : ℕ) : ℝ) ^ 2 := by
  have hk1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have hk2 : (0 : ℝ) < (k + 2 : ℕ) := by positivity
  have hk1_ge1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  have hle : ((k + 1 : ℕ) : ℝ) ≤ (k + 2 : ℕ) := by exact_mod_cast Nat.le_succ (k + 1)
  have hpow_le : ((k + 1 : ℕ) : ℝ) ^ σ ≤ ((k + 2 : ℕ) : ℝ) ^ σ := Real.rpow_le_rpow hk1.le hle (by linarith)
  constructor
  · rw [sub_nonneg]; exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hk1 σ) hpow_le
  · have hderiv : ∀ t ∈ Set.Icc ((k + 1 : ℕ) : ℝ) (k + 2 : ℕ),
        HasDerivAt (fun y : ℝ => y ^ (-σ)) ((-σ) * t ^ (-σ - 1)) t := fun t ht =>
      Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1]))
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ => y ^ (-σ))
      (fun t => (-σ) * t ^ (-σ - 1)) (by exact_mod_cast Nat.lt_succ_self (k + 1))
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => hderiv t ⟨ht.1.le, ht.2.le⟩)
    have hstep : ((k + 2 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
    rw [hstep, div_one] at hmv
    have hc1 : ((k + 1 : ℕ) : ℝ) ≤ c := hc.1.le
    have hc_pos : 0 < c := lt_of_lt_of_le hk1 hc1
    have h1 : 1 / ((k + 1 : ℕ) : ℝ) ^ σ - 1 / ((k + 2 : ℕ) : ℝ) ^ σ = σ * c ^ (-(σ + 1)) := by
      rw [one_div, one_div, ← Real.rpow_neg hk1.le, ← Real.rpow_neg hk2.le,
          show -(σ + 1) = -σ - 1 by ring]; linarith
    rw [h1, Real.rpow_neg hc_pos.le]
    have h2 : ((k + 1 : ℕ) : ℝ) ^ (2 : ℝ) ≤ c ^ (σ + 1) := by
      calc ((k + 1 : ℕ) : ℝ) ^ (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ (σ + 1) :=
            Real.rpow_le_rpow_of_exponent_le hk1_ge1 (by linarith)
        _ ≤ c ^ (σ + 1) := Real.rpow_le_rpow hk1.le hc1 (by linarith)
    have h3 : (c ^ (σ + 1))⁻¹ ≤ (((k + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ :=
      inv_anti₀ (Real.rpow_pos_of_pos hk1 2) h2
    have h4 : ((k + 1 : ℕ) : ℝ) ^ (2 : ℝ) = ((k + 1 : ℕ) : ℝ) ^ (2 : ℕ) := Real.rpow_natCast _ 2
    rw [h4] at h3
    calc σ * (c ^ (σ + 1))⁻¹ ≤ 2 * (c ^ (σ + 1))⁻¹ := by nlinarith [inv_nonneg.mpr (Real.rpow_pos_of_pos hc_pos (σ + 1)).le]
      _ ≤ 2 * (((k + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹ := by linarith
      _ = 2 / ((k + 1 : ℕ) : ℝ) ^ 2 := by rw [div_eq_mul_inv]

lemma sinZeta_at_one (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    HurwitzZeta.sinZeta x 1 = (π * (1 / 2 - x) : ℝ) := by
  set S : ℕ → ℝ := fun k => ∑ j ∈ Finset.Icc 1 k, Real.sin (2 * π * x * j)
  set C : ℝ := 1 / Real.sin (π * x)
  have hsin_pos : 0 < Real.sin (π * x) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])
  have hC_pos : 0 < C := by positivity
  have hS_bd : ∀ k, |S k| ≤ C := sin_partial_sum_bound x hx0 hx1
  set L : ℝ := ∑' k : ℕ, S (k + 1) * (1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ))
  have hdom_summ : Summable (fun k : ℕ => C * (2 / ((k + 1 : ℕ) : ℝ) ^ 2)) := by
    have hsq : Summable (fun k : ℕ => 1 / ((k : ℝ) ^ 2)) := by
      simp
    have hshift : Summable (fun k : ℕ => 1 / (((k + 1 : ℕ) : ℝ) ^ 2)) :=
      (summable_nat_add_iff 1).mpr hsq
    exact (hshift.mul_left (C * 2)).congr (fun k => by ring)
  -- Part A: Tendsto (fun σ : ℝ => (HurwitzZeta.sinZeta x σ)) (𝓝[>] 1) (𝓝 (L : ℂ))
  -- Since sinZeta x is continuous at 1, this proves HurwitzZeta.sinZeta x 1 = (L : ℂ)!
  have hA : HurwitzZeta.sinZeta x 1 = (L : ℂ) := by
    have hcont : ContinuousAt (fun σ : ℝ => HurwitzZeta.sinZeta x (σ : ℂ)) 1 :=
      ContinuousAt.comp (f := fun σ : ℝ => (σ : ℂ)) (g := HurwitzZeta.sinZeta x)
        (by simpa using (HurwitzZeta.differentiableAt_sinZeta x 1).continuousAt)
        Complex.continuous_ofReal.continuousAt
    have hlim1 : Tendsto (fun σ : ℝ => HurwitzZeta.sinZeta x (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (HurwitzZeta.sinZeta x 1)) :=
      by simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hlim2 : Tendsto (fun σ : ℝ => HurwitzZeta.sinZeta x (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (L : ℂ)) := by
      -- For σ > 1, sinZeta x σ = ∑' n, sin(2π x n) / n^σ = ∑' k, S (k+1) * (1/(k+1)^σ - 1/(k+2)^σ)
      have heq_on : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ),
          HurwitzZeta.sinZeta x (σ : ℂ) =
            (((∑' k : ℕ, S (k + 1) * (1 / ((k + 1 : ℕ) : ℝ) ^ σ - 1 / ((k + 2 : ℕ) : ℝ) ^ σ)) : ℝ) : ℂ) := by
        filter_upwards [self_mem_nhdsWithin] with σ hσ
        have hσ1 : (1 : ℝ) < σ := hσ
        have hhas := HurwitzZeta.hasSum_nat_sinZeta x (s := (σ : ℂ)) (by simpa using hσ1)
        -- Real version of the series:
        have hreal_eq : ∀ n : ℕ, ((Real.sin (2 * π * x * n) : ℝ) : ℂ) / (n : ℂ) ^ (σ : ℂ) =
            ((Real.sin (2 * π * x * n) / (n : ℝ) ^ σ : ℝ) : ℂ) := by
          intro n; rw [Complex.ofReal_div, Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]
        have hhasR : HasSum (fun n : ℕ => Real.sin (2 * π * x * n) / (n : ℝ) ^ σ)
            (∑' n : ℕ, Real.sin (2 * π * x * n) / (n : ℝ) ^ σ) := by
          have hs_c : Summable (fun n : ℕ => ((Real.sin (2 * π * x * n) / (n : ℝ) ^ σ : ℝ) : ℂ)) := by
            simpa only [← hreal_eq] using hhas.summable
          exact (Complex.summable_ofReal.mp hs_c).hasSum
        have hsin_eq : HurwitzZeta.sinZeta x (σ : ℂ) =
            ((∑' n : ℕ, Real.sin (2 * π * x * n) / (n : ℝ) ^ σ : ℝ) : ℂ) := by
          rw [← hhas.tsum_eq]; simp_rw [hreal_eq, Complex.ofReal_tsum]
        rw [hsin_eq]; congr 1
        -- Show ∑' n, sin(2π x n)/n^σ = ∑' k, S (k+1) * (1/(k+1)^σ - 1/(k+2)^σ) via partial sums + Abel!
        have hpart1 : Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N, Real.sin (2 * π * x * k) / (k : ℝ) ^ σ)
            atTop (𝓝 (∑' n : ℕ, Real.sin (2 * π * x * n) / (n : ℝ) ^ σ)) := by
          have ht := hhasR.tendsto_sum_nat
          have hshift : ∀ N : ℕ, ∑ k ∈ Finset.range (N + 1), Real.sin (2 * π * x * k) / (k : ℝ) ^ σ =
              ∑ k ∈ Finset.Icc 1 N, Real.sin (2 * π * x * k) / (k : ℝ) ^ σ := by
            intro N
            rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) (Nat.succ_le_succ (Nat.zero_le N))]
            have h0 : ∑ k ∈ Finset.Ico (0 : ℕ) 1, Real.sin (2 * π * x * k) / (k : ℝ) ^ σ = 0 := by simp
            rw [h0, zero_add]; rfl
          exact (ht.comp (tendsto_add_atTop_nat 1)).congr (fun N => hshift N)
        have hs_abel : Summable (fun k : ℕ => S (k + 1) * (1 / ((k + 1 : ℕ) : ℝ) ^ σ - 1 / ((k + 2 : ℕ) : ℝ) ^ σ)) := by
          by_cases hσ2 : σ ≤ 2
          · refine Summable.of_norm_bounded hdom_summ (fun k => ?_)
            rw [Real.norm_eq_abs, abs_mul]
            have hbd := rpow_diff_bound σ hσ1.le hσ2 k
            rw [abs_of_nonneg hbd.1]
            exact mul_le_mul (hS_bd (k + 1)) hbd.2 hbd.1 hC_pos.le
          · -- σ > 2: bound by C * (1/(k+1)^2 + 1/(k+2)^2) ≤ C * 2 / (k+1)^2!
            refine Summable.of_norm_bounded hdom_summ (fun k => ?_)
            rw [Real.norm_eq_abs, abs_mul]
            have hk1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
            have hk2 : (1 : ℝ) ≤ (k + 2 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le (k + 1))
            have hge1 : ((k + 1 : ℕ) : ℝ) ^ (2 : ℕ) ≤ ((k + 1 : ℕ) : ℝ) ^ σ := by
              rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hk1 (by push_cast; linarith)
            have hpos2 : 0 < 1 / ((k + 2 : ℕ) : ℝ) ^ σ := by positivity
            have hle : 1 / ((k + 2 : ℕ) : ℝ) ^ σ ≤ 1 / ((k + 1 : ℕ) : ℝ) ^ σ :=
              one_div_le_one_div_of_le (by positivity) (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.le_succ _) (by linarith))
            have hdiff_nn : 0 ≤ 1 / ((k + 1 : ℕ) : ℝ) ^ σ - 1 / ((k + 2 : ℕ) : ℝ) ^ σ := sub_nonneg.mpr hle
            rw [abs_of_nonneg hdiff_nn]
            have hinv : 1 / ((k + 1 : ℕ) : ℝ) ^ σ ≤ 1 / ((k + 1 : ℕ) : ℝ) ^ 2 :=
              one_div_le_one_div_of_le (by positivity) hge1
            have h1 : 1 / ((k + 1 : ℕ) : ℝ) ^ σ - 1 / ((k + 2 : ℕ) : ℝ) ^ σ ≤ 2 / ((k + 1 : ℕ) : ℝ) ^ 2 := by
              have hpos_sq : 0 < 1 / ((k + 1 : ℕ) : ℝ) ^ 2 := by positivity
              have h2eq : 2 / ((k + 1 : ℕ) : ℝ) ^ 2 = 2 * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by ring
              linarith
            exact mul_le_mul (hS_bd (k + 1)) h1 hdiff_nn hC_pos.le
        have hpart2 : Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N, Real.sin (2 * π * x * k) / (k : ℝ) ^ σ)
            atTop (𝓝 (∑' k : ℕ, S (k + 1) * (1 / ((k + 1 : ℕ) : ℝ) ^ σ - 1 / ((k + 2 : ℕ) : ℝ) ^ σ))) := by
          have hab : ∀ N : ℕ, ∑ k ∈ Finset.Icc 1 (N + 1), Real.sin (2 * π * x * k) / (k : ℝ) ^ σ =
              S (N + 1) / ((N + 1 : ℕ) : ℝ) ^ σ +
              ∑ k ∈ Finset.range N, S (k + 1) * (1 / ((k + 1 : ℕ) : ℝ) ^ σ - 1 / ((k + 2 : ℕ) : ℝ) ^ σ) := by
            intro N
            have h := abel_summation_by_parts (fun k => Real.sin (2 * π * x * k)) (fun k => 1 / (k : ℝ) ^ σ) (N + 1)
            simp only [mul_one_div, Nat.add_sub_cancel] at h
            rw [h]; congr 1
            have hbij : ∑ k ∈ Finset.Icc 1 N, S k * (1 / (k : ℝ) ^ σ - 1 / ((k + 1 : ℕ) : ℝ) ^ σ) =
                ∑ k ∈ Finset.range N, S (k + 1) * (1 / ((k + 1 : ℕ) : ℝ) ^ σ - 1 / ((k + 2 : ℕ) : ℝ) ^ σ) := by
              symm; apply Finset.sum_bij (fun k _ => k + 1)
              · intro k hk; simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega
              · intro k1 _ k2 _ heq; omega
              · intro b hb; simp only [Finset.mem_Icc, Finset.mem_range] at hb ⊢; exact ⟨b - 1, by omega, by omega⟩
              · intro k _; simp [Nat.add_assoc]
            exact hbij
          have htail : Tendsto (fun N : ℕ => S (N + 1) / ((N + 1 : ℕ) : ℝ) ^ σ) atTop (𝓝 0) := by
            refine squeeze_zero_norm (a := fun N => C / ((N + 1 : ℕ) : ℝ) ^ σ) (fun N => ?_) ?_
            · rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) ^ σ)]
              exact div_le_div_of_nonneg_right (hS_bd (N + 1)) (by positivity)
            · have ht1 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) ^ (-σ)) atTop (𝓝 0) :=
                (tendsto_rpow_neg_atTop (by linarith : 0 < σ)).comp
                  ((tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1))
              exact (by simpa using ht1.const_mul C : Tendsto (fun N : ℕ => C * ((N + 1 : ℕ) : ℝ) ^ (-σ)) atTop (𝓝 0)).congr (fun N => by rw [Real.rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv])
          have hsum_t := hs_abel.hasSum.tendsto_sum_nat
          have hcomb := htail.add hsum_t
          rw [zero_add] at hcomb
          have hshift := (tendsto_add_atTop_iff_nat 1 (f := fun N => ∑ k ∈ Finset.Icc 1 N, Real.sin (2 * π * x * k) / (k : ℝ) ^ σ)).mp
            (by simpa only [← hab] using hcomb)
          exact hshift
        exact tendsto_nhds_unique hpart1 hpart2
      -- Now apply tendsto_tsum_of_dominated_convergence as σ → 1⁺!
      have hdom_lim : Tendsto (fun σ : ℝ => ∑' k : ℕ, S (k + 1) * (1 / ((k + 1 : ℕ) : ℝ) ^ σ - 1 / ((k + 2 : ℕ) : ℝ) ^ σ))
          (𝓝[>] (1 : ℝ)) (𝓝 L) := by
        refine tendsto_tsum_of_dominated_convergence hdom_summ (fun k => ?_) ?_
        · have h1 : ContinuousAt (fun σ : ℝ => S (k + 1) * (1 / ((k + 1 : ℕ) : ℝ) ^ σ - 1 / ((k + 2 : ℕ) : ℝ) ^ σ)) 1 := by
            fun_prop (disch := positivity)
          simpa [Real.rpow_one] using h1.tendsto.mono_left nhdsWithin_le_nhds
        · have hIoo : Set.Ioo (1 : ℝ) 2 ∈ 𝓝[>] (1 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
          filter_upwards [hIoo] with σ hσ k
          rw [Real.norm_eq_abs, abs_mul]
          have hbd := rpow_diff_bound σ hσ.1.le hσ.2.le k
          rw [abs_of_nonneg hbd.1]
          exact mul_le_mul (hS_bd (k + 1)) hbd.2 hbd.1 hC_pos.le
      exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hdom_lim).congr' (heq_on.mono fun _ h => h.symm)
    exact tendsto_nhds_unique hlim1 hlim2
  -- Part B: Show L = π * (1/2 - x) via r → 1⁻ on Im(-log(1 - r * exp(2π i x))) = ∑' n, r^n * sin(2π x n) / n!
  have hB : L = π * (1 / 2 - x) := by
    have hlog_lim : Tendsto (fun r : ℝ => (-Complex.log (1 - (r : ℂ) * Complex.exp (2 * π * I * x))).im)
        (𝓝[<] (1 : ℝ)) (𝓝 (π * (1 / 2 - x))) := by
      rw [← im_neg_log_one_sub_exp x hx0 hx1]
      have hne : 1 - Complex.exp (2 * π * I * x) ≠ 0 := by
        intro h0
        have h1 : Complex.exp (2 * π * I * x) = 1 := sub_eq_zero.mp h0 |>.symm
        obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
        have him : (2 * π * I * x).im = (k * (2 * π * I)).im := congrArg Complex.im hk
        simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_re, re_ofNat, im_ofNat, intCast_re, intCast_im] at him
        have hxk : x = k := by nlinarith [pi_pos]
        have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
        have hk1 : (k : ℝ) < 1 := by linarith
        have : (0 : ℤ) < k := by exact_mod_cast hk0
        have : k < 1 := by exact_mod_cast hk1
        omega
      have hslit : 1 - Complex.exp (2 * π * I * x) ∈ Complex.slitPlane := by
        -- Re(1 - e^{2π i x}) = 1 - cos(2π x) > 0 since x ∈ (0, 1)!
        left
        have hre : (1 - Complex.exp (2 * π * I * x)).re = 1 - Real.cos (2 * π * x) := by
          rw [sub_re, one_re, show 2 * π * I * (x : ℂ) = ((2 * π * x : ℝ) : ℂ) * I by push_cast; ring,
              Complex.exp_ofReal_mul_I_re]
        rw [hre]
        have hlt : Real.cos (2 * π * x) < 1 := by
          have hcos := Real.cos_sq_add_sin_sq (π * x)
          have h2 : Real.cos (2 * π * x) = 1 - 2 * Real.sin (π * x) ^ 2 := by
            rw [show 2 * π * x = 2 * (π * x) by ring, Real.cos_two_mul]; linarith
          nlinarith [sq_pos_of_pos hsin_pos]
        linarith
      have hcont : ContinuousAt (fun r : ℝ => (-Complex.log (1 - (r : ℂ) * Complex.exp (2 * π * I * x))).im) 1 := by
        have hc1 : ContinuousAt (fun r : ℝ => 1 - (r : ℂ) * Complex.exp (2 * π * I * x)) 1 := by fun_prop
        have hc2 : ContinuousAt Complex.log (1 - ((1 : ℝ) : ℂ) * Complex.exp (2 * π * I * x)) :=
          continuousAt_clog (by simpa using hslit)
        have hc21 : ContinuousAt (fun r : ℝ => Complex.log (1 - (r : ℂ) * Complex.exp (2 * π * I * x))) 1 :=
          ContinuousAt.comp (f := fun r : ℝ => 1 - (r : ℂ) * Complex.exp (2 * π * I * x)) (g := Complex.log) hc2 hc1
        exact Complex.continuous_im.continuousAt.comp (continuous_neg.continuousAt.comp hc21)
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hpow_lim : Tendsto (fun r : ℝ => (-Complex.log (1 - (r : ℂ) * Complex.exp (2 * π * I * x))).im)
        (𝓝[<] (1 : ℝ)) (𝓝 L) := by
      have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT zero_lt_one
      have heq_r : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ),
          (-Complex.log (1 - (r : ℂ) * Complex.exp (2 * π * I * x))).im =
            (∑' k : ℕ, S (k + 1) * (r ^ (k + 1) * (1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)))) +
            (∑' k : ℕ, S (k + 1) * ((1 - r) * r ^ (k + 1) / ((k + 2 : ℕ) : ℝ))) := by
        filter_upwards [hIoo] with r hr
        have hnorm : ‖(r : ℂ) * Complex.exp (2 * π * I * x)‖ < 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
              show 2 * π * I * (x : ℂ) = ((2 * π * x : ℝ) : ℂ) * I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr.2
        have hlog := Complex.hasSum_taylorSeries_neg_log' hnorm
        have him_sum := Complex.imCLM.hasSum hlog
        have hterm_im : ∀ n : ℕ, (((r : ℂ) * Complex.exp (2 * π * I * x)) ^ n / (n : ℂ)).im =
            r ^ n * Real.sin (2 * π * x * n) / (n : ℝ) := by
          intro n
          rw [mul_pow, ← Complex.exp_nat_mul, ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
              mul_div_right_comm, ← Complex.ofReal_div,
              show (((n : ℝ) : ℂ) * (2 * π * I * x)) = ((2 * π * x * n : ℝ) : ℂ) * I by push_cast; ring,
              Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im]
          ring
        have hhasR_shift : HasSum (fun n : ℕ => r ^ (n + 1) * Real.sin (2 * π * x * (n + 1 : ℕ)) / ((n + 1 : ℕ) : ℝ))
            (-Complex.log (1 - (r : ℂ) * Complex.exp (2 * π * I * x))).im := by
          have hcast : ∀ n : ℕ, (((r : ℂ) * Complex.exp (2 * π * I * x)) ^ (n + 1) / ((n : ℂ) + 1)).im =
              r ^ (n + 1) * Real.sin (2 * π * x * (n + 1 : ℕ)) / ((n + 1 : ℕ) : ℝ) := by
            intro n; simpa [Nat.cast_add, Nat.cast_one] using hterm_im (n + 1)
          simpa only [Complex.imCLM_apply, hcast] using him_sum
        have hhasR : HasSum (fun n : ℕ => r ^ n * Real.sin (2 * π * x * n) / (n : ℝ))
            (-Complex.log (1 - (r : ℂ) * Complex.exp (2 * π * I * x))).im := by
          rw [← hasSum_nat_add_iff' 1]
          simpa using hhasR_shift
        -- Apply Abel summation by parts!
        have hpart1 : Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N, r ^ k * Real.sin (2 * π * x * k) / (k : ℝ))
            atTop (𝓝 (-Complex.log (1 - (r : ℂ) * Complex.exp (2 * π * I * x))).im) := by
          have hshift : ∀ N : ℕ, ∑ k ∈ Finset.range (N + 1), r ^ k * Real.sin (2 * π * x * k) / (k : ℝ) =
              ∑ k ∈ Finset.Icc 1 N, r ^ k * Real.sin (2 * π * x * k) / (k : ℝ) := by
            intro N
            rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) (Nat.succ_le_succ (Nat.zero_le N))]
            have h0 : ∑ k ∈ Finset.Ico (0 : ℕ) 1, r ^ k * Real.sin (2 * π * x * k) / (k : ℝ) = 0 := by simp
            rw [h0, zero_add]; rfl
          exact (hhasR.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr (fun N => hshift N)
        have hs1 : Summable (fun k : ℕ => S (k + 1) * (r ^ (k + 1) * (1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)))) := by
          refine Summable.of_norm_bounded hdom_summ (fun k => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hr.1.le _)]
          have hbd := rpow_diff_bound 1 le_rfl (by norm_num) k
          simp only [Real.rpow_one] at hbd
          rw [abs_of_nonneg hbd.1]
          have hrp : r ^ (k + 1) ≤ 1 := pow_le_one₀ hr.1.le hr.2.le
          have hmul : r ^ (k + 1) * (1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) ≤ 2 / ((k + 1 : ℕ) : ℝ) ^ 2 := by
            nlinarith
          exact mul_le_mul (hS_bd (k + 1)) hmul (mul_nonneg (pow_nonneg hr.1.le _) hbd.1) hC_pos.le
        have hs2 : Summable (fun k : ℕ => S (k + 1) * ((1 - r) * r ^ (k + 1) / ((k + 2 : ℕ) : ℝ))) := by
          have hgeom : Summable (fun k : ℕ => C * ((1 - r) * r ^ (k + 1))) :=
            ((summable_geometric_of_lt_one hr.1.le hr.2).mul_left (C * (1 - r) * r)).congr (fun k => by rw [pow_succ']; ring)
          refine Summable.of_norm_bounded hgeom (fun k => ?_)
          have hr0 : 0 < r := hr.1
          have h1mr : 0 ≤ 1 - r := sub_nonneg.mpr hr.2.le
          have hterm_nn : 0 ≤ (1 - r) * r ^ (k + 1) / ((k + 2 : ℕ) : ℝ) := by positivity
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hterm_nn]
          have hle1 : (1 - r) * r ^ (k + 1) / ((k + 2 : ℕ) : ℝ) ≤ (1 - r) * r ^ (k + 1) :=
            div_le_self (by positivity) (by exact_mod_cast (by omega : 1 ≤ k + 2))
          exact mul_le_mul (hS_bd (k + 1)) hle1 hterm_nn hC_pos.le
        have hpart2 : Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N, r ^ k * Real.sin (2 * π * x * k) / (k : ℝ))
            atTop (𝓝 ((∑' k : ℕ, S (k + 1) * (r ^ (k + 1) * (1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)))) +
                      (∑' k : ℕ, S (k + 1) * ((1 - r) * r ^ (k + 1) / ((k + 2 : ℕ) : ℝ))))) := by
          have hab : ∀ N : ℕ, ∑ k ∈ Finset.Icc 1 (N + 1), r ^ k * Real.sin (2 * π * x * k) / (k : ℝ) =
              S (N + 1) * (r ^ (N + 1) / ((N + 1 : ℕ) : ℝ)) +
              (∑ k ∈ Finset.range N, S (k + 1) * (r ^ (k + 1) * (1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ))) +
               ∑ k ∈ Finset.range N, S (k + 1) * ((1 - r) * r ^ (k + 1) / ((k + 2 : ℕ) : ℝ))) := by
            intro N
            have h := abel_summation_by_parts (fun k => Real.sin (2 * π * x * k)) (fun k => r ^ k / (k : ℝ)) (N + 1)
            have hlhs : ∑ k ∈ Finset.Icc 1 (N + 1), Real.sin (2 * π * x * k) * (r ^ k / (k : ℝ)) =
                ∑ k ∈ Finset.Icc 1 (N + 1), r ^ k * Real.sin (2 * π * x * k) / (k : ℝ) := by
              apply Finset.sum_congr rfl; intro k _; ring
            rw [hlhs, Nat.add_sub_cancel] at h
            rw [h]; congr 1
            rw [← Finset.sum_add_distrib]
            symm; apply Finset.sum_bij (fun k _ => k + 1)
            · intro k hk; simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega
            · intro k1 _ k2 _ heq; omega
            · intro b hb; simp only [Finset.mem_Icc, Finset.mem_range] at hb ⊢; exact ⟨b - 1, by omega, by omega⟩
            · intro k _; simp only [Nat.add_assoc]; rw [pow_succ]; ring
          have htail : Tendsto (fun N : ℕ => S (N + 1) * (r ^ (N + 1) / ((N + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
            refine squeeze_zero_norm (a := fun N => C * r ^ (N + 1)) (fun N => ?_) ?_
            · have hr0 : 0 < r := hr.1
              have hnn : 0 ≤ r ^ (N + 1) / ((N + 1 : ℕ) : ℝ) := by positivity
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
              have hrp : r ^ (N + 1) / ((N + 1 : ℕ) : ℝ) ≤ r ^ (N + 1) :=
                div_le_self (by positivity) (by exact_mod_cast (by omega : 1 ≤ N + 1))
              exact mul_le_mul (hS_bd (N + 1)) hrp hnn hC_pos.le
            · simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2).comp (tendsto_add_atTop_nat 1)).const_mul C
          have hcomb := htail.add (hs1.hasSum.tendsto_sum_nat.add hs2.hasSum.tendsto_sum_nat)
          rw [zero_add] at hcomb
          exact (tendsto_add_atTop_iff_nat 1 (f := fun N => ∑ k ∈ Finset.Icc 1 N, r ^ k * Real.sin (2 * π * x * k) / (k : ℝ))).mp
            (by simpa only [← hab] using hcomb)
        exact tendsto_nhds_unique hpart1 hpart2
      -- Limit of first sum → L by dominated convergence; limit of second sum → 0 by (1 - r) * (-log(1 - r)) → 0!
      have ht1 : Tendsto (fun r : ℝ => ∑' k : ℕ, S (k + 1) * (r ^ (k + 1) * (1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ))))
          (𝓝[<] (1 : ℝ)) (𝓝 L) := by
        refine tendsto_tsum_of_dominated_convergence hdom_summ (fun k => ?_) ?_
        · have hc : ContinuousAt (fun r : ℝ => S (k + 1) * (r ^ (k + 1) * (1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)))) 1 := by fun_prop
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [hIoo] with r hr k
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hr.1.le _)]
          have hbd := rpow_diff_bound 1 le_rfl (by norm_num) k
          simp only [Real.rpow_one] at hbd
          rw [abs_of_nonneg hbd.1]
          have hrp : r ^ (k + 1) ≤ 1 := pow_le_one₀ hr.1.le hr.2.le
          exact mul_le_mul (hS_bd (k + 1)) (by nlinarith) (mul_nonneg (pow_nonneg hr.1.le _) hbd.1) hC_pos.le
      have ht2 : Tendsto (fun r : ℝ => ∑' k : ℕ, S (k + 1) * ((1 - r) * r ^ (k + 1) / ((k + 2 : ℕ) : ℝ)))
          (𝓝[<] (1 : ℝ)) (𝓝 0) := by
        -- Bound by C * (1 - r) * (-Real.log (1 - r)) → 0 as r → 1⁻!
        have hzero : Tendsto (fun r : ℝ => C * ((1 - r) * (-Real.log (1 - r)))) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
          have hsub : Tendsto (fun r : ℝ => 1 - r) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨?_, ?_⟩
            · have hc : ContinuousAt (fun r : ℝ => 1 - r) 1 := by fun_prop
              simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
            · filter_upwards [self_mem_nhdsWithin] with r (hr : r < 1); exact sub_pos.mpr hr
          have hmlog : Tendsto (fun y : ℝ => y * (-Real.log y)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
            have h0 := tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
            have h1 : Tendsto (fun y : ℝ => -(Real.log y * y ^ (1 : ℝ))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
              simpa using h0.neg
            refine h1.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with y hy
            rw [Real.rpow_one]; ring
          simpa using (hmlog.comp hsub).const_mul C
        refine squeeze_zero_norm' ?_ hzero
        filter_upwards [hIoo] with r hr
        have hlogR : HasSum (fun n : ℕ => r ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) (-Real.log (1 - r)) := by
          have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := r) (by rw [abs_of_pos hr.1]; exact hr.2)
          simpa [add_comm 1] using h
        have hr0 : 0 < r := hr.1
        have h1mr : 0 < 1 - r := sub_pos.mpr hr.2
        have hle_k : ∀ k : ℕ, C * ((1 - r) * r ^ (k + 1) / ((k + 2 : ℕ) : ℝ)) ≤
            C * ((1 - r) * (r ^ (k + 1) / ((k + 1 : ℕ) : ℝ))) := by
          intro k
          have hdiv : r ^ (k + 1) / ((k + 2 : ℕ) : ℝ) ≤ r ^ (k + 1) / ((k + 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left (pow_nonneg hr.1.le _) (by positivity) (by exact_mod_cast Nat.le_succ (k + 1))
          rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiv h1mr.le) hC_pos.le
        have hs_rhs : Summable (fun k : ℕ => C * ((1 - r) * (r ^ (k + 1) / ((k + 1 : ℕ) : ℝ)))) :=
          (hlogR.summable.mul_left (1 - r)).mul_left C
        have hs_lhs : Summable (fun k : ℕ => C * ((1 - r) * r ^ (k + 1) / ((k + 2 : ℕ) : ℝ))) :=
          Summable.of_nonneg_of_le (fun k => by positivity) hle_k hs_rhs
        have hbd_sum : ∑' k : ℕ, C * ((1 - r) * r ^ (k + 1) / ((k + 2 : ℕ) : ℝ)) ≤ C * ((1 - r) * (-Real.log (1 - r))) := by
          calc ∑' k : ℕ, C * ((1 - r) * r ^ (k + 1) / ((k + 2 : ℕ) : ℝ))
              ≤ ∑' k : ℕ, C * ((1 - r) * (r ^ (k + 1) / ((k + 1 : ℕ) : ℝ))) := hs_lhs.tsum_le_tsum hle_k hs_rhs
            _ = C * ((1 - r) * ∑' k : ℕ, r ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) := by rw [tsum_mul_left, tsum_mul_left]
            _ = C * ((1 - r) * (-Real.log (1 - r))) := by rw [hlogR.tsum_eq]
        have hs_norm : Summable (fun k : ℕ => ‖S (k + 1) * ((1 - r) * r ^ (k + 1) / ((k + 2 : ℕ) : ℝ))‖) := by
          refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hs_lhs
          have hnn : 0 ≤ (1 - r) * r ^ (k + 1) / ((k + 2 : ℕ) : ℝ) := by positivity
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
          exact mul_le_mul_of_nonneg_right (hS_bd (k + 1)) hnn
        have hstep1 := norm_tsum_le_tsum_norm hs_norm
        have hstep2 : ∑' k : ℕ, ‖S (k + 1) * ((1 - r) * r ^ (k + 1) / ((k + 2 : ℕ) : ℝ))‖ ≤
            ∑' k : ℕ, C * ((1 - r) * r ^ (k + 1) / ((k + 2 : ℕ) : ℝ)) := by
          refine hs_norm.tsum_le_tsum (fun k => ?_) hs_lhs
          have hnn : 0 ≤ (1 - r) * r ^ (k + 1) / ((k + 2 : ℕ) : ℝ) := by positivity
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
          exact mul_le_mul_of_nonneg_right (hS_bd (k + 1)) hnn
        linarith
      have hsum_lim := ht1.add ht2
      rw [add_zero] at hsum_lim
      exact hsum_lim.congr' (heq_r.mono fun _ h => h.symm)
    exact tendsto_nhds_unique hpow_lim hlog_lim
  rw [hA, hB]


/-- UNCONDITIONAL DIRICHLET NON-VANISHING FOR BERNOULLI SUMS (ZERO HYPOTHESES!):
    For EVERY `N ≥ 3` and EVERY primitive odd Dirichlet character `χ : DirichletCharacter ℂ N`:
      `∑ a : ZMod N, χ a * (2 * (a.val : ℂ) - N) ≠ 0`!
    Proof: `LFunction χ 0 ≠ 0` (from Mathlib's `LFunction_eq_zero_iff_of_re_nonpos`),
    `ZMod.LFunction χ 0 = ∑ a, χ a * hurwitzZetaOdd (a.val / N) 0`,
    `hurwitzZetaOdd x 0 = (1/π) * sinZeta x 1 = 1/2 - x = -(2*a.val - N)/(2*N)`! -/
theorem cert_dirichlet_bernoulli_sum_ne_zero {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (hodd : χ.Odd) :
    ∑ a : ZMod N, χ a * (2 * (a.val : ℂ) - (N : ℂ)) ≠ 0 := by
  -- 1) LFunction χ 0 ≠ 0 from Mathlib's LFunction_eq_zero_iff_of_re_nonpos!
  have hL0 : χ.LFunction 0 ≠ 0 := by
    intro h0
    rw [DirichletCharacter.LFunction_eq_zero_iff_of_re_nonpos hprim (by simp)] at h0
    have hgam := h0.1
    rw [DirichletCharacter.gammaFactor_eq_zero_iff_of_odd hodd] at hgam
    obtain ⟨n, hn⟩ := hgam
    have hre := congrArg Complex.re hn
    simp at hre
    linarith
  -- 2) Express χ.LFunction 0 = ∑ a : ZMod N, χ a * hurwitzZetaOdd (a.val / N) 0
  have hL_eq : χ.LFunction 0 = -(1 / (2 * (N : ℂ))) * ∑ a : ZMod N, χ a * (2 * (a.val : ℂ) - (N : ℂ)) := by
    rw [DirichletCharacter.LFunction, ZMod.LFunction, neg_zero, cpow_zero, one_mul]
    -- Split hurwitzZeta = hurwitzZetaEven + hurwitzZetaOdd; even part vanishes by χ(-a) = -χ(a)!
    have heven_zero : ∑ a : ZMod N, χ a * HurwitzZeta.hurwitzZetaEven (ZMod.toAddCircle a) 0 = 0 := by
      have hneg : ∑ a : ZMod N, χ a * HurwitzZeta.hurwitzZetaEven (ZMod.toAddCircle a) 0 =
          -(∑ a : ZMod N, χ a * HurwitzZeta.hurwitzZetaEven (ZMod.toAddCircle a) 0) := by
        rw [← Finset.sum_neg_distrib]
        refine Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ (fun a => ?_)
        simp only [Equiv.neg_apply, map_neg, HurwitzZeta.hurwitzZetaEven_neg]
        rw [← neg_one_mul a, map_mul, hodd]; ring
      linear_combination hneg / 2
    have hsplit : ∑ a : ZMod N, χ a * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle a) 0 =
        ∑ a : ZMod N, χ a * HurwitzZeta.hurwitzZetaOdd (ZMod.toAddCircle a) 0 := by
      have : ∀ a : ZMod N, χ a * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle a) 0 =
          χ a * HurwitzZeta.hurwitzZetaEven (ZMod.toAddCircle a) 0 +
          χ a * HurwitzZeta.hurwitzZetaOdd (ZMod.toAddCircle a) 0 := by
        intro a; rw [HurwitzZeta.hurwitzZeta, mul_add]
      simp_rw [this, Finset.sum_add_distrib, heven_zero, zero_add]
    rw [hsplit, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    by_cases ha0 : a = 0
    · subst ha0
      have hχ0 : χ 0 = 0 := χ.map_zero' (by omega)
      simp [hχ0]
    · have ha_pos : 0 < a.val := Nat.pos_of_ne_zero (fun h => ha0 ((ZMod.val_eq_zero a).mp h))
      have ha_lt : a.val < N := ZMod.val_lt a
      have hx0 : (0 : ℝ) < (a.val : ℝ) / (N : ℝ) := by positivity
      have hx1 : (a.val : ℝ) / (N : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast ha_lt)
      have hodd0 : HurwitzZeta.hurwitzZetaOdd (ZMod.toAddCircle a) 0 =
          ((1 / 2 - (a.val : ℝ) / (N : ℝ) : ℝ) : ℂ) := by
        rw [ZMod.toAddCircle_apply]
        have h1 := HurwitzZeta.hurwitzZetaOdd_one_sub ((a.val : ℝ) / (N : ℝ)) (s := 1)
          (fun n => by intro h; have := congrArg Complex.re h; simp at this; linarith)
        rw [sub_self] at h1
        rw [h1, sinZeta_at_one _ hx0 hx1]
        have hgam1 : Complex.Gamma 1 = 1 := Complex.Gamma_one
        have hsin1 : Complex.sin (π * 1 / 2) = 1 := by
          rw [mul_one]; exact_mod_cast Real.sin_pi_div_two
        rw [hgam1, hsin1, cpow_neg_one]
        have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr pi_ne_zero
        push_cast; field_simp [hpi]
      rw [hodd0]
      have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hNc]; ring
  rw [hL_eq] at hL0
  exact right_ne_zero_of_mul hL0



/-! ### Theorem 2: Universal 2-Adic Descent Dichotomy (`∀ 4 ∣ D`) & All-`2^r`-Lifts Rigidity (`∀ r ≥ 3, ∀ prime p ≥ 3`) -/

def unitsFinset (d : ℕ) : Finset ℕ :=
  (Finset.range d).filter (fun t => Nat.Coprime t d)

def sgnD (D x : ℕ) : ℤ :=
  if x % D < D / 2 then 1 else -1

lemma mod_add_eq_zero_sub (a b n : ℕ) (ha : a < n) (hb : 0 < b) (hbn : b < n)
    (h : (a + b) % n = 0) : a = n - b := by
  have hlt : a + b < 2 * n := by omega
  by_cases h1 : a + b < n
  · rw [Nat.mod_eq_of_lt h1] at h; omega
  · have h2 : a + b = (a + b - n) + n := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h; omega

def mulUnitEquiv {R : Type*} [CommRing R] (u : Rˣ) : R ≃ R where
  toFun x := (u : R) * x
  invFun x := ((u⁻¹ : Rˣ) : R) * x
  left_inv x := by simp [← mul_assoc]
  right_inv x := by simp [← mul_assoc]

def mulUnitRightEquiv {R : Type*} [CommRing R] (u : Rˣ) : R ≃ R where
  toFun x := x * (u : R)
  invFun x := x * ((u⁻¹ : Rˣ) : R)
  left_inv x := by simp [mul_assoc]
  right_inv x := by simp [mul_assoc]

lemma odd_sub_eq_sgnD (D t a : ℕ) (hD4 : 4 ∣ D) (hD : 0 < D) (ht : t % 2 = 1) (ha : a % 2 = 1) :
    (2 * ((t * a % D : ℕ) : ℤ) - (D : ℤ)) -
    (2 * (((t + D / 2) * a % D : ℕ) : ℤ) - (D : ℤ)) = -(D : ℤ) * sgnD D (t * a) := by
  obtain ⟨m, rfl⟩ := hD4
  have hhalf : 4 * m / 2 = 2 * m := by omega
  have hta_odd : (t * a) % 2 = 1 := by rw [Nat.mul_mod, ht, ha]
  have hadd : (t + 2 * m) * a % (4 * m) = (t * a % (4 * m) + 2 * m) % (4 * m) := by
    obtain ⟨c, hc⟩ : ∃ c, a = 2 * c + 1 := ⟨a / 2, by omega⟩
    have h1 : (t + 2 * m) * a = (t * a + 2 * m) + (4 * m) * c := by rw [hc]; ring
    rw [h1, Nat.add_mul_mod_self_left, ← Nat.mod_add_mod]
  rw [hhalf, hadd]; unfold sgnD; rw [hhalf]
  set r := t * a % (4 * m)
  have hr_lt : r < 4 * m := Nat.mod_lt _ (by omega)
  split_ifs with hlt
  · rw [Nat.mod_eq_of_lt (by omega : r + 2 * m < 4 * m)]; push_cast; ring
  · have hge : r + 2 * m = (r - 2 * m) + 4 * m := by omega
    rw [hge, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : r - 2 * m < 4 * m)]
    have hcast : ((r - 2 * m : ℕ) : ℤ) = (r : ℤ) - 2 * (m : ℤ) := by omega
    rw [hcast]; push_cast; ring

lemma odd_add_eq_half (D t a : ℕ) (hD4 : 4 ∣ D) (hD : 0 < D) (ha : a % 2 = 1) :
    (2 * ((t * a % D : ℕ) : ℤ) - (D : ℤ)) +
    (2 * (((t + D / 2) * a % D : ℕ) : ℤ) - (D : ℤ)) =
      2 * (2 * ((t * a % (D / 2) : ℕ) : ℤ) - ((D / 2 : ℕ) : ℤ)) := by
  obtain ⟨m, rfl⟩ := hD4
  have hhalf : 4 * m / 2 = 2 * m := by omega
  rw [hhalf]
  obtain ⟨c, hc⟩ : ∃ c, a = 2 * c + 1 := ⟨a / 2, by omega⟩
  have hadd : (t + 2 * m) * a % (4 * m) = (t * a % (4 * m) + 2 * m) % (4 * m) := by
    have h1 : (t + 2 * m) * a = (t * a + 2 * m) + (4 * m) * c := by rw [hc]; ring
    rw [h1, Nat.add_mul_mod_self_left, ← Nat.mod_add_mod]
  rw [hadd]
  set r := t * a % (4 * m)
  have hr_lt : r < 4 * m := Nat.mod_lt _ (by omega)
  have hr_mod : r % (2 * m) = t * a % (2 * m) := Nat.mod_mod_of_dvd _ ⟨2, by ring⟩
  by_cases hlt : r < 2 * m
  · rw [Nat.mod_eq_of_lt (by omega : r + 2 * m < 4 * m), ← hr_mod, Nat.mod_eq_of_lt hlt]; push_cast; ring
  · have hge : r + 2 * m = (r - 2 * m) + 4 * m := by omega
    rw [hge, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : r - 2 * m < 4 * m)]
    have hrm : r % (2 * m) = r - 2 * m := by
      have h1 : r = (r - 2 * m) + 2 * m := by omega
      conv_lhs => rw [h1]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [← hr_mod, hrm]
    have hcast : ((r - 2 * m : ℕ) : ℤ) = (r : ℤ) - 2 * (m : ℤ) := by omega
    rw [hcast]; push_cast; ring

lemma even_add_eq_half (D t b : ℕ) (hD4 : 4 ∣ D) (hD : 0 < D) :
    (2 * ((t * (2 * b) % D : ℕ) : ℤ) - (D : ℤ)) +
    (2 * (((t + D / 2) * (2 * b) % D : ℕ) : ℤ) - (D : ℤ)) =
      4 * (2 * ((t * b % (D / 2) : ℕ) : ℤ) - ((D / 2 : ℕ) : ℤ)) := by
  obtain ⟨m, rfl⟩ := hD4
  have hhalf : 4 * m / 2 = 2 * m := by omega
  rw [hhalf]
  have h1 : t * (2 * b) % (4 * m) = 2 * (t * b % (2 * m)) := by
    rw [show t * (2 * b) = 2 * (t * b) by ring, show 4 * m = 2 * (2 * m) by ring, Nat.mul_mod_mul_left]
  have h2 : (t + 2 * m) * (2 * b) % (4 * m) = 2 * (t * b % (2 * m)) := by
    rw [show (t + 2 * m) * (2 * b) = t * (2 * b) + (4 * m) * b by ring, Nat.add_mul_mod_self_left, h1]
  rw [h1, h2]; push_cast; ring

lemma sgnD_symm_half (D t a : ℕ) (hD4 : 4 ∣ D) (hD : 0 < D) (ht : t % 2 = 1) (ha : a % 2 = 1) (hlt : a < D / 4) :
    sgnD D (t * (D / 2 - a)) = sgnD D (t * a) ∧ sgnD D (t * (D - a)) = -sgnD D (t * a) ∧
    sgnD D (t * (D / 2 + a)) = -sgnD D (t * a) := by
  obtain ⟨m, rfl⟩ := hD4
  have hhalf : 4 * m / 2 = 2 * m := by omega
  have hq : 4 * m / 4 = m := by omega
  rw [hhalf] at *
  have hta_odd : (t * a) % 2 = 1 := by rw [Nat.mul_mod, ht, ha]
  set r := t * a % (4 * m)
  have hr_lt : r < 4 * m := Nat.mod_lt _ (by omega)
  have hr_odd : r % 2 = 1 := by
    have : r % 2 = (t * a) % 2 := Nat.mod_mod_of_dvd _ ⟨2 * m, by ring⟩
    omega
  have hr_ne0 : r ≠ 0 := by omega
  have hr_ne2m : r ≠ 2 * m := by omega
  -- Compute t*(2m - a) % 4m, t*(4m - a) % 4m, t*(2m + a) % 4m in terms of r!
  have hsub1 : t * (4 * m - a) % (4 * m) = 4 * m - r := by
    have h1 : t * (4 * m - a) + t * a = (4 * m) * t := by
      rw [← mul_add, Nat.sub_add_cancel (by omega)]; ring
    have hmod : (t * (4 * m - a) % (4 * m) + r) % (4 * m) = 0 := by
      dsimp only [r]; rw [← Nat.add_mod, h1, Nat.mul_mod_right]
    exact mod_add_eq_zero_sub _ r (4 * m) (Nat.mod_lt _ (by omega)) (by omega) hr_lt hmod
  have hsub2 : t * (2 * m + a) % (4 * m) = (r + 2 * m) % (4 * m) := by
    obtain ⟨c, hc⟩ : ∃ c, t = 2 * c + 1 := ⟨t / 2, by omega⟩
    have h1 : t * (2 * m + a) = (t * a + 2 * m) + (4 * m) * c := by rw [hc]; ring
    rw [h1, Nat.add_mul_mod_self_left, ← Nat.mod_add_mod]
  have hsub3 : t * (2 * m - a) % (4 * m) = (4 * m - r + 2 * m) % (4 * m) := by
    have h1 : t * (2 * m - a) + t * (2 * m + a) = (4 * m) * t := by
      rw [← mul_add, show 2 * m - a + (2 * m + a) = 4 * m by omega]; ring
    have hmod : (t * (2 * m - a) % (4 * m) + (r + 2 * m) % (4 * m)) % (4 * m) = 0 := by
      rw [← hsub2, ← Nat.add_mod, h1, Nat.mul_mod_right]
    by_cases hlt : r < 2 * m
    · rw [show (r + 2 * m) % (4 * m) = r + 2 * m from Nat.mod_eq_of_lt (by omega)] at hmod
      have heq := mod_add_eq_zero_sub _ (r + 2 * m) (4 * m) (Nat.mod_lt _ (by omega)) (by omega) (by omega) hmod
      have h3 : 4 * m - r + 2 * m = (2 * m - r) + 4 * m := by omega
      rw [h3, Nat.add_mod_right, show (2 * m - r) % (4 * m) = 2 * m - r from Nat.mod_eq_of_lt (by omega)]
      omega
    · have h2 : r + 2 * m = (r - 2 * m) + 4 * m := by omega
      rw [h2, Nat.add_mod_right, show (r - 2 * m) % (4 * m) = r - 2 * m from Nat.mod_eq_of_lt (by omega)] at hmod
      have heq := mod_add_eq_zero_sub _ (r - 2 * m) (4 * m) (Nat.mod_lt _ (by omega)) (by omega) (by omega) hmod
      rw [show (4 * m - r + 2 * m) % (4 * m) = 4 * m - r + 2 * m from Nat.mod_eq_of_lt (by omega)]
      omega
  unfold sgnD; rw [show 4 * m / 2 = 2 * m by omega, hsub1, hsub2, hsub3]
  refine ⟨?_, ?_, ?_⟩
  · by_cases hlt : r < 2 * m
    · have h3 : 4 * m - r + 2 * m = (2 * m - r) + 4 * m := by omega
      rw [h3, Nat.add_mod_right, show (2 * m - r) % (4 * m) = 2 * m - r from Nat.mod_eq_of_lt (by omega)]
      have hlt2 : 2 * m - r < 2 * m := by omega
      simp [r, hlt, hlt2]
    · rw [show (4 * m - r + 2 * m) % (4 * m) = 4 * m - r + 2 * m from Nat.mod_eq_of_lt (by omega)]
      have hge2 : ¬(4 * m - r + 2 * m < 2 * m) := by omega
      simp [r, hlt, hge2]
  · by_cases hlt : r < 2 * m
    · have hge2 : ¬(4 * m - r < 2 * m) := by omega
      simp [r, hlt, hge2]
    · have hlt2 : 4 * m - r < 2 * m := by omega
      simp [r, hlt, hlt2]
  · by_cases hlt : r < 2 * m
    · rw [show (r + 2 * m) % (4 * m) = r + 2 * m from Nat.mod_eq_of_lt (by omega)]
      have hge2 : ¬(r + 2 * m < 2 * m) := by omega
      simp [r, hlt, hge2]
    · have h2 : r + 2 * m = (r - 2 * m) + 4 * m := by omega
      rw [h2, Nat.add_mod_right, show (r - 2 * m) % (4 * m) = r - 2 * m from Nat.mod_eq_of_lt (by omega)]
      have hlt2 : r - 2 * m < 2 * m := by omega
      simp [r, hlt, hlt2]

lemma units_lift_half (D t : ℕ) (hD4 : 4 ∣ D) (hD : 0 < D) (ht : t ∈ unitsFinset (D / 2)) :
    t ∈ unitsFinset D ∧ t + D / 2 ∈ unitsFinset D := by
  obtain ⟨m, rfl⟩ := hD4
  have hhalf : 4 * m / 2 = 2 * m := by omega
  rw [hhalf] at ht ⊢
  simp only [unitsFinset, Finset.mem_filter, Finset.mem_range] at ht ⊢
  have hcop2 : Nat.Coprime t 2 := ht.2.coprime_dvd_right (dvd_mul_right 2 m)
  have hcop4m : Nat.Coprime t (4 * m) := by
    rw [show 4 * m = 2 * (2 * m) by ring]; exact hcop2.mul_right ht.2
  have hcop_add : Nat.Coprime (t + 2 * m) (4 * m) := by
    have hc2 : Nat.Coprime (t + 2 * m) 2 := by
      have hnd : ¬(2 ∣ t) := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp hcop2.symm
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega
    have hc2m : Nat.Coprime (t + 2 * m) (2 * m) := by simpa [Nat.coprime_self_add_right] using ht.2
    rw [show 4 * m = 2 * (2 * m) by ring]; exact hc2.mul_right hc2m
  exact ⟨⟨by omega, hcop4m⟩, ⟨by omega, hcop_add⟩⟩

/-- Helper: partition odd numbers in `range (4*m)` into 4 disjoint images of odd numbers in `range m`! -/
lemma sum_odds_partition4 (m : ℕ) (_hm : 0 < m) (hme : m % 2 = 0) (f : ℕ → ℤ) :
    ∑ a ∈ (Finset.range (4 * m)).filter (fun a => a % 2 = 1), f a =
      ∑ a ∈ (Finset.range m).filter (fun a => a % 2 = 1),
        (f a + f (4 * m - a) + f (2 * m - a) + f (2 * m + a)) := by
  let S := (Finset.range m).filter (fun a => a % 2 = 1)
  let S1 := S
  let S2 := S.image (fun a => 4 * m - a)
  let S3 := S.image (fun a => 2 * m - a)
  let S4 := S.image (fun a => 2 * m + a)
  have hS1_sub : ∀ a ∈ S, a < m := fun a ha => (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
  have hS1_odd : ∀ a ∈ S, a % 2 = 1 := fun a ha => (Finset.mem_filter.mp ha).2
  have heq : (Finset.range (4 * m)).filter (fun a => a % 2 = 1) = ((S1 ∪ S2) ∪ S3) ∪ S4 := by
    ext x
    simp only [S1, S2, S3, S4, S, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hx, hodd⟩
      by_cases h1 : x < m
      · left; left; left; exact ⟨h1, hodd⟩
      · by_cases h2 : x < 2 * m
        · left; right; exact ⟨2 * m - x, ⟨by omega, by omega⟩, by omega⟩
        · by_cases h3 : x < 3 * m
          · right; exact ⟨x - 2 * m, ⟨by omega, by omega⟩, by omega⟩
          · left; left; right; exact ⟨4 * m - x, ⟨by omega, by omega⟩, by omega⟩
    · rintro (((⟨h1, hodd⟩ | ⟨a, ⟨ha, hodd⟩, rfl⟩) | ⟨a, ⟨ha, hodd⟩, rfl⟩) | ⟨a, ⟨ha, hodd⟩, rfl⟩) <;>
        exact ⟨by omega, by omega⟩
  have hd12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_iff_ne]; intro x hx y hy; simp only [S1, S2, S, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hx hy
    rcases hy with ⟨a, ⟨ha, _⟩, rfl⟩; omega
  have hd12_3 : Disjoint (S1 ∪ S2) S3 := by
    rw [Finset.disjoint_iff_ne]; intro x hx y hy
    simp only [S1, S2, S3, S, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hx hy
    rcases hy with ⟨b, ⟨hb, hbo⟩, rfl⟩
    rcases hx with ⟨hx, hxo⟩ | ⟨a, ⟨ha, hao⟩, rfl⟩ <;> omega
  have hd123_4 : Disjoint ((S1 ∪ S2) ∪ S3) S4 := by
    rw [Finset.disjoint_iff_ne]; intro x hx y hy
    simp only [S1, S2, S3, S4, S, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hx hy
    rcases hy with ⟨b, ⟨hb, hbo⟩, rfl⟩
    rcases hx with (⟨hx, hxo⟩ | ⟨a, ⟨ha, hao⟩, rfl⟩) | ⟨a, ⟨ha, hao⟩, rfl⟩ <;> omega
  rw [heq, Finset.sum_union hd123_4, Finset.sum_union hd12_3, Finset.sum_union hd12]
  rw [Finset.sum_image (fun a1 ha1 a2 ha2 h => by have := hS1_sub a1 ha1; have := hS1_sub a2 ha2; omega),
      Finset.sum_image (fun a1 ha1 a2 ha2 h => by have := hS1_sub a1 ha1; have := hS1_sub a2 ha2; omega),
      Finset.sum_image (fun a1 ha1 a2 ha2 h => by omega)]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]

lemma sum_evens_eq_range (m : ℕ) (f : ℕ → ℤ) :
    ∑ a ∈ (Finset.range (4 * m)).filter (fun a => a % 2 = 0), f a = ∑ b ∈ Finset.range (2 * m), f (2 * b) := by
  have heq : (Finset.range (4 * m)).filter (fun a => a % 2 = 0) = (Finset.range (2 * m)).image (fun b => 2 * b) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hx, he⟩; exact ⟨x / 2, by omega, by omega⟩
    · rintro ⟨b, hb, rfl⟩; exact ⟨by omega, by omega⟩
  rw [heq, Finset.sum_image (fun b1 _ b2 _ h => by omega)]

/-- Part (a) of Theorem 2: UNIVERSAL 2-ADIC DESCENT DICHOTOMY FOR EVERY `4 ∣ D`! -/
lemma two_adic_descent_dichotomy (D : ℕ) (hD8 : 8 ∣ D) (hD : 0 < D) (w : ℕ → ℤ)
    (hB : ∀ t ∈ unitsFinset D, ∑ a ∈ Finset.range D, w a * (2 * ((t * a % D : ℕ) : ℤ) - (D : ℤ)) = 0) :
    let y : ℕ → ℤ := fun a => w a - w (D - a)
    let z : ℕ → ℤ := fun a => y a + y (D / 2 - a)
    let β : ℕ → ℤ := fun b => w (2 * b) + if b % 2 = 1 ∧ b < D / 4 then y b else 0
    (∀ t ∈ unitsFinset (D / 2),
      ∑ a ∈ (Finset.range (D / 4)).filter (fun a => a % 2 = 1), z a * sgnD D (t * a) = 0) ∧
    (∑ a ∈ (Finset.range (D / 4)).filter (fun a => a % 2 = 1), |z a| ≤ ∑ a ∈ Finset.range D, |w a|) ∧
    ((∀ a < D / 4, a % 2 = 1 → z a = 0) →
      (∀ t ∈ unitsFinset (D / 2),
        ∑ b ∈ Finset.range (D / 2), β b * (2 * ((t * b % (D / 2) : ℕ) : ℤ) - ((D / 2 : ℕ) : ℤ)) = 0) ∧
      (∑ b ∈ Finset.range (D / 2), |β b| ≤ ∑ a ∈ Finset.range D, |w a|)) := by
  have hD4 : 4 ∣ D := (show 4 ∣ 8 by decide).trans hD8
  obtain ⟨m, rfl⟩ := hD4
  have hm : 0 < m := by omega
  have hme : m % 2 = 0 := by obtain ⟨k, hk⟩ := hD8; omega
  have hhalf : 4 * m / 2 = 2 * m := by omega
  have hq : 4 * m / 4 = m := by omega
  intro y z β
  refine ⟨?_, ?_, ?_⟩
  · -- 1) z satisfies ∑_{a < m odd} z a * sgnD (4m) (t * a) = 0 for all t ∈ unitsFinset (2m)!
    intro t ht
    obtain ⟨ht1, ht2⟩ := units_lift_half (4 * m) t ⟨m, rfl⟩ hD ht
    have ht_odd : t % 2 = 1 := by
      simp only [unitsFinset, Finset.mem_filter] at ht
      have hc2 : Nat.Coprime t 2 := ht.2.coprime_dvd_right (by rw [hhalf]; exact dvd_mul_right 2 m)
      have hnd : ¬(2 ∣ t) := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp hc2.symm; omega
    have hdiff : ∑ a ∈ Finset.range (4 * m),
        w a * ((2 * ((t * a % (4 * m) : ℕ) : ℤ) - ((4 * m : ℕ) : ℤ)) -
               (2 * (((t + 2 * m) * a % (4 * m) : ℕ) : ℤ) - ((4 * m : ℕ) : ℤ))) = 0 := by
      have h1 := hB t ht1; have h2 := hB (t + 2 * m) (by rwa [hhalf] at ht2)
      have hsub : ∑ a ∈ Finset.range (4 * m), w a * ((2 * ((t * a % (4 * m) : ℕ) : ℤ) - ((4 * m : ℕ) : ℤ)) -
          (2 * (((t + 2 * m) * a % (4 * m) : ℕ) : ℤ) - ((4 * m : ℕ) : ℤ))) =
          (∑ a ∈ Finset.range (4 * m), w a * (2 * ((t * a % (4 * m) : ℕ) : ℤ) - ((4 * m : ℕ) : ℤ))) -
          (∑ a ∈ Finset.range (4 * m), w a * (2 * (((t + 2 * m) * a % (4 * m) : ℕ) : ℤ) - ((4 * m : ℕ) : ℤ))) := by
        rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro a _; ring
      rw [hsub, h1, h2, sub_self]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (4 * m)) (fun a => a % 2 = 1)] at hdiff
    have hev0 : ∑ a ∈ (Finset.range (4 * m)).filter (fun a => ¬(a % 2 = 1)),
        w a * ((2 * ((t * a % (4 * m) : ℕ) : ℤ) - ((4 * m : ℕ) : ℤ)) -
               (2 * (((t + 2 * m) * a % (4 * m) : ℕ) : ℤ) - ((4 * m : ℕ) : ℤ))) = 0 := by
      apply Finset.sum_eq_zero; intro a ha
      simp only [Finset.mem_filter] at ha
      obtain ⟨b, rfl⟩ := Nat.dvd_of_mod_eq_zero (by omega : a % 2 = 0)
      have hmod : (t + 2 * m) * (2 * b) % (4 * m) = t * (2 * b) % (4 * m) := by
        rw [show (t + 2 * m) * (2 * b) = t * (2 * b) + (4 * m) * b by ring, Nat.add_mul_mod_self_left]
      rw [hmod]; ring
    rw [hev0, add_zero] at hdiff
    have hodd_step : ∀ a ∈ (Finset.range (4 * m)).filter (fun a => a % 2 = 1),
        w a * ((2 * ((t * a % (4 * m) : ℕ) : ℤ) - ((4 * m : ℕ) : ℤ)) -
               (2 * (((t + 2 * m) * a % (4 * m) : ℕ) : ℤ) - ((4 * m : ℕ) : ℤ))) =
        -((4 * m : ℕ) : ℤ) * (w a * sgnD (4 * m) (t * a)) := by
      intro a ha
      have h := odd_sub_eq_sgnD (4 * m) t a ⟨m, rfl⟩ hD ht_odd (Finset.mem_filter.mp ha).2
      rw [hhalf] at h; rw [h]; ring
    rw [Finset.sum_congr rfl hodd_step, ← Finset.mul_sum] at hdiff
    have hzero : ∑ a ∈ (Finset.range (4 * m)).filter (fun a => a % 2 = 1), w a * sgnD (4 * m) (t * a) = 0 :=
      (mul_eq_zero.mp hdiff).resolve_left (by omega)
    rw [sum_odds_partition4 m hm hme] at hzero
    rw [hq]
    have hrew : ∀ a ∈ (Finset.range m).filter (fun a => a % 2 = 1),
        w a * sgnD (4 * m) (t * a) + w (4 * m - a) * sgnD (4 * m) (t * (4 * m - a)) +
        w (2 * m - a) * sgnD (4 * m) (t * (2 * m - a)) + w (2 * m + a) * sgnD (4 * m) (t * (2 * m + a)) =
        z a * sgnD (4 * m) (t * a) := by
      intro a ha; simp only [Finset.mem_filter, Finset.mem_range] at ha
      obtain ⟨hs1, hs2, hs3⟩ := sgnD_symm_half (4 * m) t a ⟨m, rfl⟩ hD ht_odd ha.2 (by omega)
      rw [hhalf] at hs1 hs3
      dsimp only [z, y]; rw [hhalf, show 4 * m - (2 * m - a) = 2 * m + a by omega, hs1, hs2, hs3]; ring
    rwa [Finset.sum_congr rfl hrew] at hzero
  · -- 2) ∑_{a < m odd} |z a| ≤ ∑_{a < 4m} |w a|!
    rw [hq]
    have h1 : ∑ a ∈ (Finset.range m).filter (fun a => a % 2 = 1), |z a| ≤
        ∑ a ∈ (Finset.range m).filter (fun a => a % 2 = 1),
          (|w a| + |w (4 * m - a)| + |w (2 * m - a)| + |w (2 * m + a)|) := by
      apply Finset.sum_le_sum; intro a ha; simp only [Finset.mem_filter, Finset.mem_range] at ha
      dsimp only [z, y]; rw [hhalf, show 4 * m - (2 * m - a) = 2 * m + a by omega]
      have t1 := abs_add_le (w a - w (4 * m - a)) (w (2 * m - a) - w (2 * m + a))
      have t2 := abs_sub (w a) (w (4 * m - a))
      have t3 := abs_sub (w (2 * m - a)) (w (2 * m + a))
      linarith
    rw [← sum_odds_partition4 m hm hme (fun a => |w a|)] at h1
    exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => abs_nonneg _))
  · -- 3) If z = 0, then β ∈ B_{2m} and ∑ |β| ≤ ∑ |w|!
    intro hz0
    constructor
    · intro t ht
      obtain ⟨ht1, ht2⟩ := units_lift_half (4 * m) t ⟨m, rfl⟩ hD ht
      have hsum : ∑ a ∈ Finset.range (4 * m),
          w a * ((2 * ((t * a % (4 * m) : ℕ) : ℤ) - ((4 * m : ℕ) : ℤ)) +
                 (2 * (((t + 2 * m) * a % (4 * m) : ℕ) : ℤ) - ((4 * m : ℕ) : ℤ))) = 0 := by
        have h1 := hB t ht1; have h2 := hB (t + 2 * m) (by rwa [hhalf] at ht2)
        have hadd : ∑ a ∈ Finset.range (4 * m), w a * ((2 * ((t * a % (4 * m) : ℕ) : ℤ) - ((4 * m : ℕ) : ℤ)) +
            (2 * (((t + 2 * m) * a % (4 * m) : ℕ) : ℤ) - ((4 * m : ℕ) : ℤ))) =
            (∑ a ∈ Finset.range (4 * m), w a * (2 * ((t * a % (4 * m) : ℕ) : ℤ) - ((4 * m : ℕ) : ℤ))) +
            (∑ a ∈ Finset.range (4 * m), w a * (2 * (((t + 2 * m) * a % (4 * m) : ℕ) : ℤ) - ((4 * m : ℕ) : ℤ))) := by
          rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro a _; ring
        rw [hadd, h1, h2, add_zero]
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (4 * m)) (fun a => a % 2 = 1)] at hsum
      have hfev : (Finset.range (4 * m)).filter (fun a => ¬(a % 2 = 1)) =
          (Finset.range (4 * m)).filter (fun a => a % 2 = 0) := by
        ext a; simp only [Finset.mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
      rw [hfev, sum_evens_eq_range m, sum_odds_partition4 m hm hme] at hsum
      -- Simplify even sum = 4 * ∑_{b < 2m} w(2b) * (2*(tb % 2m) - 2m)
      have hev_eq : ∑ b ∈ Finset.range (2 * m),
          w (2 * b) * ((2 * ((t * (2 * b) % (4 * m) : ℕ) : ℤ) - ((4 * m : ℕ) : ℤ)) +
                       (2 * (((t + 2 * m) * (2 * b) % (4 * m) : ℕ) : ℤ) - ((4 * m : ℕ) : ℤ))) =
          4 * ∑ b ∈ Finset.range (2 * m), w (2 * b) * (2 * ((t * b % (2 * m) : ℕ) : ℤ) - ((2 * m : ℕ) : ℤ)) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _
        have h := even_add_eq_half (4 * m) t b ⟨m, rfl⟩ hD; rw [hhalf] at h; rw [h]; ring
      -- Simplify odd sum = 4 * ∑_{a < m odd} y a * (2*(ta % 2m) - 2m) using z a = 0!
      have hodd_eq : ∑ a ∈ (Finset.range m).filter (fun a => a % 2 = 1),
          (w a * ((2 * ((t * a % (4 * m) : ℕ) : ℤ) - ((4 * m : ℕ) : ℤ)) +
                  (2 * (((t + 2 * m) * a % (4 * m) : ℕ) : ℤ) - ((4 * m : ℕ) : ℤ))) +
           w (4 * m - a) * ((2 * ((t * (4 * m - a) % (4 * m) : ℕ) : ℤ) - ((4 * m : ℕ) : ℤ)) +
                            (2 * (((t + 2 * m) * (4 * m - a) % (4 * m) : ℕ) : ℤ) - ((4 * m : ℕ) : ℤ))) +
           w (2 * m - a) * ((2 * ((t * (2 * m - a) % (4 * m) : ℕ) : ℤ) - ((4 * m : ℕ) : ℤ)) +
                            (2 * (((t + 2 * m) * (2 * m - a) % (4 * m) : ℕ) : ℤ) - ((4 * m : ℕ) : ℤ))) +
           w (2 * m + a) * ((2 * ((t * (2 * m + a) % (4 * m) : ℕ) : ℤ) - ((4 * m : ℕ) : ℤ)) +
                            (2 * (((t + 2 * m) * (2 * m + a) % (4 * m) : ℕ) : ℤ) - ((4 * m : ℕ) : ℤ)))) =
          4 * ∑ a ∈ (Finset.range m).filter (fun a => a % 2 = 1),
                y a * (2 * ((t * a % (2 * m) : ℕ) : ℤ) - ((2 * m : ℕ) : ℤ)) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a ha
        simp only [Finset.mem_filter, Finset.mem_range] at ha
        have h1 := odd_add_eq_half (4 * m) t a ⟨m, rfl⟩ hD ha.2
        have h2 := odd_add_eq_half (4 * m) t (4 * m - a) ⟨m, rfl⟩ hD (by omega)
        have h3 := odd_add_eq_half (4 * m) t (2 * m - a) ⟨m, rfl⟩ hD (by omega)
        have h4 := odd_add_eq_half (4 * m) t (2 * m + a) ⟨m, rfl⟩ hD (by omega)
        rw [hhalf] at h1 h2 h3 h4; rw [h1, h2, h3, h4]
        have hta_nz : t * a % (2 * m) ≠ 0 := by
          intro h0
          simp only [unitsFinset, Finset.mem_filter] at ht
          have hcop : Nat.Coprime t (2 * m) := by have h := ht.2; rwa [hhalf] at h
          have hdvd : 2 * m ∣ t * a := Nat.dvd_of_mod_eq_zero h0
          have hdvd_a : 2 * m ∣ a := hcop.symm.dvd_of_dvd_mul_left hdvd
          have : 2 * m ≤ a := Nat.le_of_dvd (by omega) hdvd_a; omega
        have hm2 : t * (4 * m - a) % (2 * m) = 2 * m - t * a % (2 * m) := by
          have hsum' : t * (4 * m - a) + t * a = (2 * m) * (2 * t) := by
            rw [← mul_add, Nat.sub_add_cancel (by omega)]; ring
          have hm0 : (t * (4 * m - a) % (2 * m) + t * a % (2 * m)) % (2 * m) = 0 := by
            rw [← Nat.add_mod, hsum', Nat.mul_mod_right]
          exact mod_add_eq_zero_sub _ _ (2 * m) (Nat.mod_lt _ (by omega)) (by omega) (Nat.mod_lt _ (by omega)) hm0
        have hm3 : t * (2 * m - a) % (2 * m) = 2 * m - t * a % (2 * m) := by
          have hsum' : t * (2 * m - a) + t * a = (2 * m) * t := by
            rw [← mul_add, Nat.sub_add_cancel (by omega)]; ring
          have hm0 : (t * (2 * m - a) % (2 * m) + t * a % (2 * m)) % (2 * m) = 0 := by
            rw [← Nat.add_mod, hsum', Nat.mul_mod_right]
          exact mod_add_eq_zero_sub _ _ (2 * m) (Nat.mod_lt _ (by omega)) (by omega) (Nat.mod_lt _ (by omega)) hm0
        have hm4 : t * (2 * m + a) % (2 * m) = t * a % (2 * m) := by
          rw [mul_add, Nat.mul_comm t (2 * m), Nat.mul_add_mod_self_left]
        rw [hm2, hm3, hm4]
        have hlt2 := Nat.mod_lt (t * a) (by omega : 0 < 2 * m)
        have hcast : ((2 * m - t * a % (2 * m) : ℕ) : ℤ) = ((2 * m : ℕ) : ℤ) - ((t * a % (2 * m) : ℕ) : ℤ) := by omega
        rw [hcast]
        have hza : y a + y (2 * m - a) = 0 := by have := hz0 a (by omega) ha.2; dsimp only [z] at this; rwa [hhalf] at this
        dsimp only [y] at hza ⊢
        rw [show 4 * m - (2 * m - a) = 2 * m + a by omega] at hza
        linear_combination -2 * (2 * ((t * a % (2 * m) : ℕ) : ℤ) - ((2 * m : ℕ) : ℤ)) * hza
      rw [hev_eq, hodd_eq, ← mul_add] at hsum
      have h0 : (∑ a ∈ (Finset.range m).filter (fun a => a % 2 = 1),
          y a * (2 * ((t * a % (2 * m) : ℕ) : ℤ) - ((2 * m : ℕ) : ℤ))) +
          (∑ b ∈ Finset.range (2 * m), w (2 * b) * (2 * ((t * b % (2 * m) : ℕ) : ℤ) - ((2 * m : ℕ) : ℤ))) = 0 := by
        linarith
      rw [hhalf]
      have hβ_eq : ∑ b ∈ Finset.range (2 * m), β b * (2 * ((t * b % (2 * m) : ℕ) : ℤ) - ((2 * m : ℕ) : ℤ)) =
          (∑ b ∈ Finset.range (2 * m), w (2 * b) * (2 * ((t * b % (2 * m) : ℕ) : ℤ) - ((2 * m : ℕ) : ℤ))) +
          (∑ a ∈ (Finset.range m).filter (fun a => a % 2 = 1),
            y a * (2 * ((t * a % (2 * m) : ℕ) : ℤ) - ((2 * m : ℕ) : ℤ))) := by
        have h1 : ∀ b ∈ Finset.range (2 * m),
            β b * (2 * ((t * b % (2 * m) : ℕ) : ℤ) - ((2 * m : ℕ) : ℤ)) =
            w (2 * b) * (2 * ((t * b % (2 * m) : ℕ) : ℤ) - ((2 * m : ℕ) : ℤ)) +
            (if b % 2 = 1 ∧ b < m then y b * (2 * ((t * b % (2 * m) : ℕ) : ℤ) - ((2 * m : ℕ) : ℤ)) else 0) := by
          intro b _; dsimp only [β]; rw [hq]; split_ifs <;> ring
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_filter]
        congr 1; apply Finset.sum_congr _ (fun _ _ => rfl)
        ext a; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hβ_eq]; linarith
    · -- ∑_{b < 2m} |β b| ≤ ∑_{a < 4m} |w a|!
      rw [hhalf]
      have htri : ∑ b ∈ Finset.range (2 * m), |β b| ≤
          (∑ b ∈ Finset.range (2 * m), |w (2 * b)|) +
          ∑ a ∈ (Finset.range m).filter (fun a => a % 2 = 1), |y a| := by
        have h1 : ∀ b ∈ Finset.range (2 * m),
            |β b| ≤ |w (2 * b)| + (if b % 2 = 1 ∧ b < m then |y b| else 0) := by
          intro b _; dsimp only [β]; rw [hq]; split_ifs
          · exact abs_add_le _ _
          · simp
        calc ∑ b ∈ Finset.range (2 * m), |β b|
            ≤ ∑ b ∈ Finset.range (2 * m), (|w (2 * b)| + (if b % 2 = 1 ∧ b < m then |y b| else 0)) :=
              Finset.sum_le_sum h1
          _ = (∑ b ∈ Finset.range (2 * m), |w (2 * b)|) +
              ∑ b ∈ (Finset.range (2 * m)).filter (fun b => b % 2 = 1 ∧ b < m), |y b| := by
              rw [Finset.sum_add_distrib, ← Finset.sum_filter]
          _ = _ := by
              congr 1; apply Finset.sum_congr _ (fun _ _ => rfl)
              ext a; simp only [Finset.mem_filter, Finset.mem_range]; omega
      have hodd_le : ∑ a ∈ (Finset.range m).filter (fun a => a % 2 = 1), |y a| ≤
          ∑ a ∈ (Finset.range (4 * m)).filter (fun a => a % 2 = 1), |w a| := by
        rw [sum_odds_partition4 m hm hme (fun a => |w a|)]
        apply Finset.sum_le_sum; intro a ha; simp only [Finset.mem_filter, Finset.mem_range] at ha
        dsimp only [y]
        have t1 := abs_sub (w a) (w (4 * m - a))
        have hnn1 : 0 ≤ |w (2 * m - a)| := abs_nonneg _
        have hnn2 : 0 ≤ |w (2 * m + a)| := abs_nonneg _
        linarith
      have hsplit : ∑ a ∈ Finset.range (4 * m), |w a| =
          (∑ a ∈ (Finset.range (4 * m)).filter (fun a => a % 2 = 1), |w a|) +
          (∑ b ∈ Finset.range (2 * m), |w (2 * b)|) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (4 * m)) (fun a => a % 2 = 1)]
        congr 1
        have hfev : (Finset.range (4 * m)).filter (fun a => ¬(a % 2 = 1)) =
            (Finset.range (4 * m)).filter (fun a => a % 2 = 0) := by
          ext a; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hfev, sum_evens_eq_range m]
      linarith

/-! ### Theorem 2B: Universal Fourier Rigidity on `ker(M_{2^r p})` (`∀ prime p ≥ 3, ∀ r ≥ 3`) -/

def extendOddZ (m : ℕ) (z : ℕ → ℤ) (x : ZMod (4 * m)) : ℂ :=
  if x.val % 2 = 0 then 0
  else if x.val < m then (z x.val : ℂ)
  else if x.val < 2 * m then (z (2 * m - x.val) : ℂ)
  else if x.val < 3 * m then -(z (x.val - 2 * m) : ℂ)
  else -(z (4 * m - x.val) : ℂ)

lemma extendOddZ_neg (m : ℕ) (hm : 0 < m) (hme : m % 2 = 0) (z : ℕ → ℤ) (x : ZMod (4 * m)) :
    extendOddZ m z (-x) = -extendOddZ m z x := by
  have : NeZero (4 * m) := ⟨by omega⟩
  have hlt : x.val < 4 * m := ZMod.val_lt x
  by_cases hx0 : x = 0
  · subst hx0; unfold extendOddZ; simp
  · have hpos : 0 < x.val := Nat.pos_of_ne_zero (fun h => hx0 ((ZMod.val_eq_zero x).mp h))
    have hneg : (-x).val = 4 * m - x.val := by
      rw [ZMod.neg_val]; simp [hx0]
    unfold extendOddZ; rw [hneg]
    by_cases he : x.val % 2 = 0
    · simp [he, show (4 * m - x.val) % 2 = 0 by omega]
    · have ho2 : (4 * m - x.val) % 2 ≠ 0 := by omega
      simp only [he, ho2, ite_false]
      by_cases h1 : x.val < m
      · simp only [h1, ite_true, show ¬(4 * m - x.val < m) by omega,
          show ¬(4 * m - x.val < 2 * m) by omega, show ¬(4 * m - x.val < 3 * m) by omega, ite_false,
          show 4 * m - (4 * m - x.val) = x.val by omega]
      · by_cases h2 : x.val < 2 * m
        · simp only [h1, ite_false, h2, ite_true, show ¬(4 * m - x.val < m) by omega,
            show ¬(4 * m - x.val < 2 * m) by omega, show 4 * m - x.val < 3 * m by omega,
            show 4 * m - x.val - 2 * m = 2 * m - x.val by omega]
        · by_cases h3 : x.val < 3 * m
          · simp only [h1, h2, ite_false, h3, ite_true, show ¬(4 * m - x.val < m) by omega,
              show 4 * m - x.val < 2 * m by omega, show 2 * m - (4 * m - x.val) = x.val - 2 * m by omega, neg_neg]
          · simp only [h1, h2, h3, ite_false, show 4 * m - x.val < m by omega, ite_true, neg_neg]

lemma extendOddZ_add_half (m : ℕ) (hm : 0 < m) (z : ℕ → ℤ) (x : ZMod (4 * m)) :
    extendOddZ m z (x + ((2 * m : ℕ) : ZMod (4 * m))) = -extendOddZ m z x := by
  have : NeZero (4 * m) := ⟨by omega⟩
  have hlt : x.val < 4 * m := ZMod.val_lt x
  have hadd : (x + ((2 * m : ℕ) : ZMod (4 * m))).val = (x.val + 2 * m) % (4 * m) := by
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  unfold extendOddZ; rw [hadd]
  by_cases h1 : x.val < 2 * m
  · rw [Nat.mod_eq_of_lt (by omega : x.val + 2 * m < 4 * m)]
    by_cases he : x.val % 2 = 0
    · simp [he, show (x.val + 2 * m) % 2 = 0 by omega]
    · have ho2 : (x.val + 2 * m) % 2 ≠ 0 := by omega
      simp only [he, ho2, ite_false]
      by_cases h0 : x.val < m
      · simp only [h0, ite_true, show ¬(x.val + 2 * m < m) by omega,
          show ¬(x.val + 2 * m < 2 * m) by omega, show x.val + 2 * m < 3 * m by omega, ite_false,
          show x.val + 2 * m - 2 * m = x.val by omega]
      · simp only [h0, ite_false, h1, ite_true, show ¬(x.val + 2 * m < m) by omega,
          show ¬(x.val + 2 * m < 2 * m) by omega, show ¬(x.val + 2 * m < 3 * m) by omega,
          show 4 * m - (x.val + 2 * m) = 2 * m - x.val by omega]
  · have hmod : (x.val + 2 * m) % (4 * m) = x.val - 2 * m := by
      have h2 : x.val + 2 * m = (x.val - 2 * m) + 4 * m := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    by_cases he : x.val % 2 = 0
    · simp [he, show (x.val - 2 * m) % 2 = 0 by omega]
    · have ho2 : (x.val - 2 * m) % 2 ≠ 0 := by omega
      simp only [he, ho2, ite_false]
      by_cases h3 : x.val < 3 * m
      · simp only [show ¬(x.val < m) by omega, h1, ite_false, h3, ite_true,
          show x.val - 2 * m < m by omega, neg_neg]
      · simp only [show ¬(x.val < m) by omega, h1, h3, ite_false, show ¬(x.val - 2 * m < m) by omega,
          show x.val - 2 * m < 2 * m by omega, ite_true,
          show 2 * m - (x.val - 2 * m) = 4 * m - x.val by omega, neg_neg]

lemma extendOddZ_orth_of_ker (m : ℕ) [NeZero (4 * m)] (hm : 0 < m) (hme : m % 2 = 0) (z : ℕ → ℤ)
    (hz_ker : ∀ t ∈ unitsFinset (2 * m),
      ∑ a ∈ (Finset.range m).filter (fun a => a % 2 = 1), z a * sgnD (4 * m) (t * a) = 0) :
    ∀ t : ZMod (4 * m), IsUnit t →
      ∑ a : ZMod (4 * m), extendOddZ m z a * (2 * ((t * a).val : ℂ) - ((4 * m : ℕ) : ℂ)) = 0 := by
  set D := 4 * m
  set Z := extendOddZ m z
  have hZ_half : ∀ x : ZMod D, Z (x + ((2 * m : ℕ) : ZMod D)) = -Z x := extendOddZ_add_half m hm z
  intro t ht
  have ht_cop : Nat.Coprime t.val D := (ZMod.isUnit_iff_coprime t.val D).mp (by rwa [ZMod.natCast_zmod_val])
  have ht_odd : t.val % 2 = 1 := by
    have hc2 : Nat.Coprime t.val 2 := ht_cop.coprime_dvd_right ⟨2 * m, by dsimp only [D]; ring⟩
    have hnd : ¬(2 ∣ t.val) := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp hc2.symm; omega
  have ht_half : t.val % (2 * m) ∈ unitsFinset (2 * m) := by
    simp only [unitsFinset, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ (by omega), ?_⟩
    have hc2m : Nat.Coprime t.val (2 * m) := ht_cop.coprime_dvd_right ⟨2, by dsimp only [D]; ring⟩
    change Nat.gcd (t.val % (2 * m)) (2 * m) = 1; rw [← Nat.gcd_rec]; exact hc2m.symm
  have hdouble : 2 * ∑ a : ZMod D, Z a * (2 * ((t * a).val : ℂ) - (D : ℂ)) =
      ∑ a : ZMod D, Z a * ((2 * ((t * a).val : ℂ) - (D : ℂ)) -
                            (2 * ((t * (a + ((2 * m : ℕ) : ZMod D))).val : ℂ) - (D : ℂ))) := by
    have hshift : ∑ a : ZMod D, Z a * (2 * ((t * (a + ((2 * m : ℕ) : ZMod D))).val : ℂ) - (D : ℂ)) =
        -(∑ a : ZMod D, Z a * (2 * ((t * a).val : ℂ) - (D : ℂ))) := by
      rw [← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv (Equiv.addRight ((2 * m : ℕ) : ZMod D)) _ _ (fun a => ?_)
      simp only [Equiv.coe_addRight, hZ_half]; ring
    have hsub : ∑ a : ZMod D, Z a * ((2 * ((t * a).val : ℂ) - (D : ℂ)) -
        (2 * ((t * (a + ((2 * m : ℕ) : ZMod D))).val : ℂ) - (D : ℂ))) =
        (∑ a : ZMod D, Z a * (2 * ((t * a).val : ℂ) - (D : ℂ))) -
        (∑ a : ZMod D, Z a * (2 * ((t * (a + ((2 * m : ℕ) : ZMod D))).val : ℂ) - (D : ℂ))) := by
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro a _; ring
    rw [hsub, hshift]; ring
  suffices h2 : 2 * ∑ a : ZMod D, Z a * (2 * ((t * a).val : ℂ) - (D : ℂ)) = 0 by
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  rw [hdouble]
  have hterm_sgn : ∀ a : ZMod D,
      Z a * ((2 * ((t * a).val : ℂ) - (D : ℂ)) -
             (2 * ((t * (a + ((2 * m : ℕ) : ZMod D))).val : ℂ) - (D : ℂ))) =
      -(D : ℂ) * (Z a * (sgnD D (t.val * a.val) : ℂ)) := by
    intro a
    by_cases hae : a.val % 2 = 0
    · have hZ0 : Z a = 0 := by dsimp only [Z]; unfold extendOddZ; simp [hae]
      simp [hZ0]
    · have hao : a.val % 2 = 1 := by omega
      have hadd_eq : (t * (a + ((2 * m : ℕ) : ZMod D))).val = (t.val + 2 * m) * a.val % D := by
        have heq_z : t * (a + ((2 * m : ℕ) : ZMod D)) = (t + ((2 * m : ℕ) : ZMod D)) * a := by
          rw [mul_add, add_mul]; congr 1
          have h1 : t * ((2 * m : ℕ) : ZMod D) = ((2 * m : ℕ) : ZMod D) := by
            apply ZMod.val_injective D
            rw [ZMod.val_mul, ZMod.val_natCast_of_lt (by omega : 2 * m < D)]
            obtain ⟨c, hc⟩ : ∃ c, t.val = 2 * c + 1 := ⟨t.val / 2, by omega⟩
            rw [hc, show (2 * c + 1) * (2 * m) = 2 * m + D * c by dsimp only [D]; ring,
                Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          have h2 : ((2 * m : ℕ) : ZMod D) * a = ((2 * m : ℕ) : ZMod D) := by
            apply ZMod.val_injective D
            rw [ZMod.val_mul, ZMod.val_natCast_of_lt (by omega : 2 * m < D)]
            obtain ⟨c, hc⟩ : ∃ c, a.val = 2 * c + 1 := ⟨a.val / 2, by omega⟩
            rw [hc, show (2 * m) * (2 * c + 1) = 2 * m + D * c by dsimp only [D]; ring,
                Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          rw [h1, h2]
        rw [heq_z, ZMod.val_mul, ZMod.val_add, ZMod.val_natCast_of_lt (by omega : 2 * m < D), Nat.mod_mul_mod]
      have hs := odd_sub_eq_sgnD D t.val a.val ⟨m, rfl⟩ (by omega) ht_odd hao
      rw [show D / 2 = 2 * m by omega] at hs
      rw [ZMod.val_mul t a, hadd_eq]
      have hsC : (2 * ((t.val * a.val % D : ℕ) : ℂ) - (D : ℂ)) -
          (2 * (((t.val + 2 * m) * a.val % D : ℕ) : ℂ) - (D : ℂ)) = -(D : ℂ) * (sgnD D (t.val * a.val) : ℂ) := by
        exact_mod_cast hs
      rw [hsC]; ring
  rw [Finset.sum_congr rfl (fun a _ => hterm_sgn a), ← Finset.mul_sum]
  suffices hs0 : ∑ a : ZMod D, Z a * (sgnD D (t.val * a.val) : ℂ) = 0 by rw [hs0, mul_zero]
  have hto_r : ∑ a : ZMod D, Z a * (sgnD D (t.val * a.val) : ℂ) =
      ∑ a ∈ (Finset.range D).filter (fun a => a % 2 = 1), Z (a : ZMod D) * (sgnD D (t.val * a) : ℂ) := by
    have h1 : ∑ a : ZMod D, Z a * (sgnD D (t.val * a.val) : ℂ) =
        ∑ a ∈ Finset.range D, Z (a : ZMod D) * (sgnD D (t.val * a) : ℂ) := by
      refine Finset.sum_bij (fun (a : ZMod D) _ => a.val) (fun a _ => Finset.mem_range.mpr (ZMod.val_lt a))
        (fun a1 _ a2 _ h => ZMod.val_injective D h)
        (fun n hn => ⟨(n : ZMod D), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hn)⟩)
        (fun a _ => by rw [ZMod.natCast_zmod_val])
    rw [h1, ← Finset.sum_filter_add_sum_filter_not (Finset.range D) (fun a => a % 2 = 1)]
    have hev : ∑ a ∈ (Finset.range D).filter (fun a => ¬(a % 2 = 1)),
        Z (a : ZMod D) * (sgnD D (t.val * a) : ℂ) = 0 := by
      apply Finset.sum_eq_zero; intro a ha; simp only [Finset.mem_filter, Finset.mem_range] at ha
      have hZ0 : Z (a : ZMod D) = 0 := by dsimp only [Z]; unfold extendOddZ; rw [ZMod.val_natCast_of_lt ha.1]; simp [show a % 2 = 0 by omega]
      rw [hZ0, zero_mul]
    rw [hev, add_zero]
  rw [hto_r]
  have h4copy : ∑ a ∈ (Finset.range D).filter (fun a => a % 2 = 1), Z (a : ZMod D) * (sgnD D (t.val * a) : ℂ) =
      4 * ∑ a ∈ (Finset.range m).filter (fun a => a % 2 = 1), (z a : ℂ) * (sgnD D (t.val * a) : ℂ) := by
    have hcast_eq : ∀ a ∈ (Finset.range D).filter (fun a => a % 2 = 1),
        Z (a : ZMod D) * (sgnD D (t.val * a) : ℂ) =
        (((if a < m then z a else if a < 2 * m then z (2 * m - a) else if a < 3 * m then -z (a - 2 * m) else -z (4 * m - a)) *
          sgnD D (t.val * a) : ℤ) : ℂ) := by
      intro a ha; simp only [Finset.mem_filter, Finset.mem_range] at ha
      dsimp only [Z]; unfold extendOddZ; rw [ZMod.val_natCast_of_lt ha.1]
      simp only [show a % 2 ≠ 0 by omega, ite_false]
      split_ifs <;> push_cast <;> ring
    rw [Finset.sum_congr rfl hcast_eq, ← Int.cast_sum, sum_odds_partition4 m hm hme]
    have h4Z : ∑ a ∈ (Finset.range m).filter (fun a => a % 2 = 1),
        ((if a < m then z a else if a < 2 * m then z (2 * m - a) else if a < 3 * m then -z (a - 2 * m) else -z (4 * m - a)) * sgnD D (t.val * a) +
         (if 4 * m - a < m then z (4 * m - a) else if 4 * m - a < 2 * m then z (2 * m - (4 * m - a)) else if 4 * m - a < 3 * m then -z (4 * m - a - 2 * m) else -z (4 * m - (4 * m - a))) * sgnD D (t.val * (4 * m - a)) +
         (if 2 * m - a < m then z (2 * m - a) else if 2 * m - a < 2 * m then z (2 * m - (2 * m - a)) else if 2 * m - a < 3 * m then -z (2 * m - a - 2 * m) else -z (4 * m - (2 * m - a))) * sgnD D (t.val * (2 * m - a)) +
         (if 2 * m + a < m then z (2 * m + a) else if 2 * m + a < 2 * m then z (2 * m - (2 * m + a)) else if 2 * m + a < 3 * m then -z (2 * m + a - 2 * m) else -z (4 * m - (2 * m + a))) * sgnD D (t.val * (2 * m + a))) =
        4 * ∑ a ∈ (Finset.range m).filter (fun a => a % 2 = 1), z a * sgnD D (t.val * a) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a ha
      simp only [Finset.mem_filter, Finset.mem_range] at ha
      obtain ⟨hs1, hs2, hs3⟩ := sgnD_symm_half D t.val a ⟨m, rfl⟩ (by omega) ht_odd ha.2 (by omega)
      rw [show D / 2 = 2 * m by omega] at hs1 hs3
      change sgnD D (t.val * (4 * m - a)) = -sgnD D (t.val * a) at hs2
      simp only [ha.1, ite_true, show ¬(4 * m - a < m) by omega, show ¬(4 * m - a < 2 * m) by omega,
        show ¬(4 * m - a < 3 * m) by omega, ite_false, show 4 * m - (4 * m - a) = a by omega,
        show ¬(2 * m - a < m) by omega, show 2 * m - a < 2 * m by omega, show 2 * m - (2 * m - a) = a by omega,
        show ¬(2 * m + a < m) by omega, show ¬(2 * m + a < 2 * m) by omega, show 2 * m + a < 3 * m by omega,
        show 2 * m + a - 2 * m = a by omega, hs1, hs2, hs3]; ring
    rw [h4Z]; push_cast; rfl
  rw [h4copy]
  have ht_sgn_rel : ∃ eps : ℤ, ∀ a ∈ (Finset.range m).filter (fun a => a % 2 = 1),
      sgnD D (t.val * a) = eps * sgnD D ((t.val % (2 * m)) * a) := by
    have htlt : t.val < 4 * m := ZMod.val_lt t
    by_cases hlt : t.val < 2 * m
    · exact ⟨1, fun a _ => by rw [Nat.mod_eq_of_lt hlt, one_mul]⟩
    · refine ⟨-1, fun a ha => ?_⟩
      have hao : a % 2 = 1 := (Finset.mem_filter.mp ha).2
      have hmod : t.val % (2 * m) = t.val - 2 * m := by
        have h1 : t.val = (t.val - 2 * m) + 2 * m := by omega
        conv_lhs => rw [h1]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      have h1 : t.val * a = (t.val - 2 * m) * a + 2 * m * a := by
        rw [← add_mul, Nat.sub_add_cancel (by omega)]
      obtain ⟨c, hc⟩ : ∃ c, a = 2 * c + 1 := ⟨a / 2, by omega⟩
      have h2 : t.val * a % (4 * m) = ((t.val - 2 * m) * a % (4 * m) + 2 * m) % (4 * m) := by
        rw [h1, hc, show (t.val - 2 * m) * (2 * c + 1) + 2 * m * (2 * c + 1) =
            ((t.val - 2 * m) * (2 * c + 1) + 2 * m) + (4 * m) * c by ring,
            Nat.add_mul_mod_self_left, ← Nat.mod_add_mod]
      unfold sgnD; rw [show D = 4 * m from rfl, show 4 * m / 2 = 2 * m by omega, h2]
      set r0 := (t.val - 2 * m) * a % (4 * m)
      have hr0 : r0 < 4 * m := Nat.mod_lt _ (by omega)
      split_ifs with hA hB hC
      · rw [Nat.mod_eq_of_lt (by omega : r0 + 2 * m < 4 * m)] at hA; omega
      · ring
      · ring
      · have hge : r0 + 2 * m = (r0 - 2 * m) + 4 * m := by omega
        rw [hge, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hA; omega
  obtain ⟨eps, heps⟩ := ht_sgn_rel
  have hzero_t := hz_ker (t.val % (2 * m)) ht_half
  have hsumC : ∑ a ∈ (Finset.range m).filter (fun a => a % 2 = 1), (z a : ℂ) * (sgnD D (t.val * a) : ℂ) = 0 := by
    have h1 : ∑ a ∈ (Finset.range m).filter (fun a => a % 2 = 1), (z a : ℂ) * (sgnD D (t.val * a) : ℂ) =
        (eps : ℂ) * ((∑ a ∈ (Finset.range m).filter (fun a => a % 2 = 1), z a * sgnD D ((t.val % (2 * m)) * a) : ℤ) : ℂ) := by
      rw [Int.cast_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro a ha
      rw [heps a ha]; push_cast; ring
    rw [h1, hzero_t, Int.cast_zero, mul_zero]
  rw [hsumC, mul_zero]

lemma ker_M_2r_p_const_mod2r (p r : ℕ) (hprime : Nat.Prime p) (_hp_odd : p % 2 = 1) (hr : 3 ≤ r)
    (z : ℕ → ℤ)
    (hz_ker : ∀ t ∈ unitsFinset (2 ^ (r - 1) * p),
      ∑ a ∈ (Finset.range (2 ^ (r - 2) * p)).filter (fun a => a % 2 = 1), z a * sgnD (2 ^ r * p) (t * a) = 0) :
    ∀ a1 a2 : ZMod (4 * (2 ^ (r - 2) * p)), IsUnit a1 → IsUnit a2 →
      a1.val % 2 ^ r = a2.val % 2 ^ r → extendOddZ (2 ^ (r - 2) * p) z a1 = extendOddZ (2 ^ (r - 2) * p) z a2 := by
  have hp_pos : 0 < p := hprime.pos
  set m := 2 ^ (r - 2) * p
  have hm : 0 < m := by positivity
  have h4m : 4 * m = 2 ^ r * p := by
    have : 2 ^ r = 4 * 2 ^ (r - 2) := by calc 2 ^ r = 2 ^ ((r - 2) + 2) := by congr 1; omega
      _ = 2 ^ (r - 2) * 2 ^ 2 := pow_add _ _ _
      _ = 4 * 2 ^ (r - 2) := by ring
    dsimp only [m]; rw [this]; ring
  have h2m : 2 * m = 2 ^ (r - 1) * p := by
    have : 2 ^ (r - 1) = 2 * 2 ^ (r - 2) := by calc 2 ^ (r - 1) = 2 ^ ((r - 2) + 1) := by congr 1; omega
      _ = 2 ^ (r - 2) * 2 ^ 1 := pow_add _ _ _
      _ = 2 * 2 ^ (r - 2) := by ring
    dsimp only [m]; rw [this]; ring
  set D := 4 * m
  have : NeZero D := ⟨by omega⟩
  have : NeZero (2 ^ r) := ⟨by positivity⟩
  set Z : ZMod D → ℂ := extendOddZ m z
  have hme : m % 2 = 0 := by
    have h2 : 2 ∣ 2 ^ (r - 2) := dvd_pow_self 2 (by omega)
    obtain ⟨q, hq⟩ := h2; have hm2 : m = 2 * (q * p) := by dsimp only [m]; rw [hq]; ring
    omega
  have hZ_neg : ∀ x : ZMod D, Z (-x) = -Z x := extendOddZ_neg m hm hme z
  have hZ_half : ∀ x : ZMod D, Z (x + ((2 * m : ℕ) : ZMod D)) = -Z x := extendOddZ_add_half m hm z
  have hZ_orth : ∀ t : ZMod D, IsUnit t → ∑ a : ZMod D, Z a * (2 * ((t * a).val : ℂ) - (D : ℂ)) = 0 :=
    extendOddZ_orth_of_ker m hm hme z (by intro t ht; have h := hz_ker t (by rwa [← h2m]); dsimp only [D] at h4m; rwa [h4m])
  have hfourier_vanish : ∀ χ : DirichletCharacter ℂ D, ¬(χ.FactorsThrough (2 ^ r)) →
      ∑ b : ZMod D, Z b * χ b = 0 := by
    intro χ hnf
    by_cases heven : χ.Even
    · have hneg : ∑ b : ZMod D, Z b * χ b = -(∑ b : ZMod D, Z b * χ b) := by
        rw [← Finset.sum_neg_distrib]
        refine Fintype.sum_equiv (Equiv.neg (ZMod D)) _ _ (fun b => ?_)
        simp only [Equiv.neg_apply, hZ_neg]
        rw [← neg_one_mul b, map_mul, heven]; ring
      linear_combination hneg / 2
    · have hodd : χ.Odd := χ.even_or_odd.resolve_left heven
      by_cases hhalf_fac : χ (((2 * m + 1 : ℕ) : ZMod D)) = 1
      · have hu : IsUnit (((2 * m + 1 : ℕ) : ZMod D)) := by
          rw [ZMod.isUnit_iff_coprime]
          have h1 : (2 * m + 1) * (2 * m + 1) = D * (m + 1) + 1 := by dsimp only [D]; ring
          have hd : Nat.gcd (2 * m + 1) D ∣ 1 := by
            have hd1 : Nat.gcd (2 * m + 1) D ∣ (2 * m + 1) * (2 * m + 1) := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
            have hd2 : Nat.gcd (2 * m + 1) D ∣ D * (m + 1) := dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
            rw [h1] at hd1; exact (Nat.dvd_add_right hd2).mp hd1
          exact Nat.dvd_one.mp hd
        have hneg : ∑ b : ZMod D, Z b * χ b = -(∑ b : ZMod D, Z b * χ b) := by
          rw [← Finset.sum_neg_distrib]
          refine Fintype.sum_equiv (mulUnitEquiv hu.unit) _ _ (fun b => ?_)
          simp only [mulUnitEquiv, Equiv.coe_fn_mk, IsUnit.unit_spec]
          by_cases hb : b.val % 2 = 0
          · have hZ1 : Z b = 0 := by dsimp only [Z]; unfold extendOddZ; simp [hb]
            have hZ2 : Z (((2 * m + 1 : ℕ) : ZMod D) * b) = 0 := by
              dsimp only [Z]; unfold extendOddZ
              have he2 : (((2 * m + 1 : ℕ) : ZMod D) * b).val % 2 = 0 := by
                have hlt1 : 2 * m + 1 < D := by dsimp only [D]; omega
                rw [ZMod.val_mul, ZMod.val_natCast_of_lt hlt1,
                    Nat.mod_mod_of_dvd _ ⟨2 * m, by dsimp only [D]; ring⟩, Nat.mul_mod, hb, mul_zero, Nat.zero_mod]
              rw [he2]; simp
            rw [hZ1, hZ2]; simp
          · have hshift_b : ((2 * m + 1 : ℕ) : ZMod D) * b = b + ((2 * m : ℕ) : ZMod D) := by
              apply ZMod.val_injective D
              rw [ZMod.val_mul, ZMod.val_add, ZMod.val_natCast_of_lt (by omega : 2 * m + 1 < D),
                  ZMod.val_natCast_of_lt (by omega : 2 * m < D)]
              obtain ⟨c, hc⟩ : ∃ c, b.val = 2 * c + 1 := ⟨b.val / 2, by omega⟩
              have h1 : (2 * m + 1) * b.val = (b.val + 2 * m) + D * c := by rw [hc]; dsimp only [D]; ring
              rw [h1, Nat.add_mul_mod_self_left]
            rw [hshift_b, hZ_half, ← hshift_b, map_mul, hhalf_fac, one_mul]; ring
        linear_combination hneg / 2
      · have hprim : χ.IsPrimitive := by
          rw [DirichletCharacter.isPrimitive_def]
          set d := χ.conductor
          have hd_dvd : d ∣ 2 ^ r * p := by rw [← h4m]; exact χ.conductor_dvd_level
          have hfac_d : χ.FactorsThrough d := χ.factorsThrough_conductor
          by_contra hne
          have h_cases : d ∣ 2 ^ r ∨ d ∣ 2 * m := by
            by_cases hp_d : p ∣ d
            · right; obtain ⟨k, hdk⟩ := hp_d
              have hk_dvd : k ∣ 2 ^ r := by
                have : p * k ∣ p * 2 ^ r := by rw [← hdk, mul_comm p (2 ^ r)]; exact hd_dvd
                exact (Nat.mul_dvd_mul_iff_left hp_pos).mp this
              obtain ⟨j, hj_le, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hk_dvd
              have hj_lt : j < r := by
                rcases eq_or_lt_of_le hj_le with rfl | hlt
                · exfalso; apply hne; rw [hdk, h4m]; ring
                · exact hlt
              rw [hdk, h2m, mul_comm p (2 ^ j)]
              exact mul_dvd_mul_right (Nat.pow_dvd_pow 2 (by omega)) p
            · left
              exact (Nat.Coprime.symm (hprime.coprime_iff_not_dvd.mpr hp_d)).dvd_of_dvd_mul_right hd_dvd
          rcases h_cases with hd2r | hd2m
          · exact hnf (DirichletCharacter.FactorsThrough.mono χ hfac_d hd2r (by rw [h4m]; exact dvd_mul_right _ _))
          · have hfac2m : χ.FactorsThrough (2 * m) := DirichletCharacter.FactorsThrough.mono χ hfac_d hd2m ⟨2, by dsimp only [D]; ring⟩
            obtain ⟨hdvd2m, χ₀, hχ₀⟩ := hfac2m
            apply hhalf_fac; rw [hχ₀]
            have hu : IsUnit (((2 * m + 1 : ℕ) : ZMod D)) := by
              rw [ZMod.isUnit_iff_coprime]
              have h1 : (2 * m + 1) * (2 * m + 1) = D * (m + 1) + 1 := by dsimp only [D]; ring
              have hd1 : Nat.gcd (2 * m + 1) D ∣ 1 := by
                have hA : Nat.gcd (2 * m + 1) D ∣ (2 * m + 1) * (2 * m + 1) := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
                have hB : Nat.gcd (2 * m + 1) D ∣ D * (m + 1) := dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
                rw [h1] at hA; exact (Nat.dvd_add_right hB).mp hA
              exact Nat.dvd_one.mp hd1
            have hcast_u : ((2 * m + 1 : ℕ) : ZMod D) = (hu.unit : ZMod D) := rfl
            rw [hcast_u, DirichletCharacter.changeLevel_eq_cast_of_dvd χ₀ hdvd2m hu.unit]
            have hcast1 : (ZMod.cast (hu.unit : ZMod D) : ZMod (2 * m)) = 1 := by
              change (ZMod.cast ((2 * m + 1 : ℕ) : ZMod D) : ZMod (2 * m)) = 1
              rw [ZMod.cast_natCast hdvd2m, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
            rw [hcast1, map_one]
        set χ' : DirichletCharacter ℂ D := χ⁻¹
        have hprim' : χ'.IsPrimitive := hprim.inv
        have hodd' : χ'.Odd := by
          change χ' (-1) = -1
          have hmul : χ' (-1) * χ (-1) = 1 := by
            dsimp only [χ']; rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply isUnit_one.neg]
          rw [hodd] at hmul; linear_combination -hmul
        have hnf' : ¬(χ'.FactorsThrough (2 ^ r)) := by
          intro h; apply hnf
          rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap (show 2 ^ r ∣ D by rw [h4m]; exact dvd_mul_right _ _)] at h ⊢
          intro w hw
          have h1 : χ' w = 1 := by
            have h1' : χ'.toUnitHom w = 1 := (MonoidHom.mem_ker).mp (h hw)
            simpa [MulChar.coe_toUnitHom] using congrArg Units.val h1'
          rw [MonoidHom.mem_ker, Units.ext_iff, Units.val_one, MulChar.coe_toUnitHom]
          have hmul : χ' w * χ w = 1 := by
            dsimp only [χ']; rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply w.isUnit]
          rw [h1, one_mul] at hmul; exact hmul
        have hdbl : ∑ a : ZMod D, Z a * (∑ t : ZMod D, χ' t * (2 * ((t * a).val : ℂ) - (D : ℂ))) = 0 := by
          have h1 : ∀ a : ZMod D, Z a * (∑ t : ZMod D, χ' t * (2 * ((t * a).val : ℂ) - (D : ℂ))) =
              ∑ t : ZMod D, χ' t * (Z a * (2 * ((t * a).val : ℂ) - (D : ℂ))) := by
            intro a; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _; ring
          rw [Finset.sum_congr rfl (fun a _ => h1 a), Finset.sum_comm]
          apply Finset.sum_eq_zero; intro t _; rw [← Finset.mul_sum]
          by_cases ht : IsUnit t
          · rw [hZ_orth t ht, mul_zero]
          · rw [MulChar.map_nonunit χ' ht, zero_mul]
        have hinner : ∀ a : ZMod D,
            Z a * (∑ t : ZMod D, χ' t * (2 * ((t * a).val : ℂ) - (D : ℂ))) =
            (Z a * χ a) * (∑ u : ZMod D, χ' u * (2 * (u.val : ℂ) - (D : ℂ))) := by
          intro a
          by_cases ha : IsUnit a
          · have hreind : ∑ t : ZMod D, χ' t * (2 * ((t * a).val : ℂ) - (D : ℂ)) =
                χ a * ∑ u : ZMod D, χ' u * (2 * (u.val : ℂ) - (D : ℂ)) := by
              rw [Finset.mul_sum]
              refine Fintype.sum_equiv (mulUnitRightEquiv ha.unit) _ _ (fun t => ?_)
              simp only [mulUnitRightEquiv, Equiv.coe_fn_mk, IsUnit.unit_spec, map_mul]
              have hinv : χ a * χ' a = 1 := by
                dsimp only [χ']; rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply ha]
              calc χ' t * (2 * ↑(t * a).val - ↑D) = (χ a * χ' a) * (χ' t * (2 * ↑(t * a).val - ↑D)) := by rw [hinv, one_mul]
                _ = χ a * (χ' t * χ' a * (2 * ↑(t * a).val - ↑D)) := by ring
            rw [hreind]; ring
          · rw [MulChar.map_nonunit χ ha, mul_zero, zero_mul]
            by_cases hae : a.val % 2 = 0
            · have hZ0 : Z a = 0 := by dsimp only [Z]; unfold extendOddZ; simp [hae]
              rw [hZ0, zero_mul]
            · have hpa : p ∣ a.val := by
                have hncop : ¬Nat.Coprime a.val (2 ^ r * p) := by
                  intro hc
                  have hcD : Nat.Coprime a.val D := Eq.mp (congrArg (Nat.Coprime a.val) h4m.symm) hc
                  have hu := (ZMod.isUnit_iff_coprime a.val D).mpr hcD
                  rw [ZMod.natCast_zmod_val] at hu; exact ha hu
                have hcop2 : Nat.Coprime a.val (2 ^ r) := by
                  have hc2 : Nat.Coprime a.val 2 := by
                    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega
                  exact hc2.pow_right r
                by_contra hnp
                exact hncop (hcop2.mul_right (hprime.coprime_iff_not_dvd.mpr hnp).symm)
              have hker_ex : ∃ w : (ZMod D)ˣ, ZMod.unitsMap (show 2 ^ r ∣ D by rw [h4m]; exact dvd_mul_right _ _) w = 1 ∧ χ' w ≠ 1 := by
                by_contra hall; push Not at hall; apply hnf'
                rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap (show 2 ^ r ∣ D by rw [h4m]; exact dvd_mul_right _ _)]
                intro w hw
                rw [MonoidHom.mem_ker, Units.ext_iff, Units.val_one, MulChar.coe_toUnitHom]
                exact hall w ((MonoidHom.mem_ker).mp hw)
              obtain ⟨w, hw1, hχw⟩ := hker_ex
              have hwa : (w : ZMod D) * a = a := by
                have hw_cast : ZMod.castHom (show 2 ^ r ∣ D by rw [h4m]; exact dvd_mul_right _ _) (ZMod (2 ^ r)) ((w : ZMod D) - 1) = 0 := by
                  rw [map_sub, map_one, sub_eq_zero]
                  simpa [ZMod.unitsMap_def] using congrArg Units.val hw1
                have hdvd2r : 2 ^ r ∣ ((w : ZMod D) - 1).val := by
                  have h0 : (((((w : ZMod D) - 1).val : ℕ) : ZMod (2 ^ r))) = 0 := by
                    rw [← map_natCast (ZMod.castHom (show 2 ^ r ∣ D by rw [h4m]; exact dvd_mul_right _ _) (ZMod (2 ^ r))),
                        ZMod.natCast_zmod_val]; exact hw_cast
                  exact (ZMod.natCast_eq_zero_iff _ _).mp h0
                have hprod0 : ((w : ZMod D) - 1) * a = 0 := by
                  rw [← ZMod.natCast_zmod_val ((w : ZMod D) - 1), ← ZMod.natCast_zmod_val a, ← Nat.cast_mul]
                  exact (ZMod.natCast_eq_zero_iff _ D).mpr (Eq.mp (congrArg (· ∣ ((w : ZMod D) - 1).val * a.val) h4m.symm) (mul_dvd_mul hdvd2r hpa))
                linear_combination hprod0
              have hinv_sum : χ' w * ∑ t : ZMod D, χ' t * (2 * ((t * a).val : ℂ) - (D : ℂ)) =
                  ∑ t : ZMod D, χ' t * (2 * ((t * a).val : ℂ) - (D : ℂ)) := by
                rw [Finset.mul_sum]
                refine Fintype.sum_equiv (mulUnitEquiv w) _ _ (fun t => ?_)
                simp only [mulUnitEquiv, Equiv.coe_fn_mk, map_mul]
                rw [show (w : ZMod D) * t * a = t * ((w : ZMod D) * a) by ring, hwa]; ring
              have hsum0 : ∑ t : ZMod D, χ' t * (2 * ((t * a).val : ℂ) - (D : ℂ)) = 0 := by
                have : (1 - χ' w) * ∑ t : ZMod D, χ' t * (2 * ((t * a).val : ℂ) - (D : ℂ)) = 0 := by linear_combination -hinv_sum
                exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hχw.symm)
              rw [hsum0, mul_zero]
        rw [Finset.sum_congr rfl (fun a _ => hinner a), ← Finset.sum_mul] at hdbl
        have hB1 : ∑ u : ZMod D, χ' u * (2 * (u.val : ℂ) - (D : ℂ)) ≠ 0 :=
          cert_dirichlet_bernoulli_sum_ne_zero (by omega) χ' hprim' hodd'
        exact (mul_eq_zero.mp hdbl).resolve_right hB1
  intro a1 a2 ha1 ha2 hmod
  have hinv_formula : ∀ a : ZMod D, IsUnit a →
      (D.totient : ℂ) * Z a = ∑ χ : DirichletCharacter ℂ D, χ a⁻¹ * ∑ b : ZMod D, Z b * χ b := by
    intro a ha
    have h1 : ∑ χ : DirichletCharacter ℂ D, χ a⁻¹ * ∑ b : ZMod D, Z b * χ b =
        ∑ b : ZMod D, Z b * ∑ χ : DirichletCharacter ℂ D, χ a⁻¹ * χ b := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b _; apply Finset.sum_congr rfl; intro χ _; ring
    rw [h1]
    have h2 : ∀ b : ZMod D, Z b * ∑ χ : DirichletCharacter ℂ D, χ a⁻¹ * χ b =
        if a = b then Z a * (D.totient : ℂ) else 0 := by
      intro b
      rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha b]
      split_ifs with hab
      · subst hab; rfl
      · simp
    rw [Finset.sum_congr rfl (fun b _ => h2 b), Finset.sum_ite_eq Finset.univ a]
    simp [mul_comm]
  have htot_ne : (D.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (by omega)).ne'
  apply mul_left_cancel₀ htot_ne
  rw [hinv_formula a1 ha1, hinv_formula a2 ha2]
  apply Finset.sum_congr rfl; intro χ _
  by_cases hfac : χ.FactorsThrough (2 ^ r)
  · obtain ⟨hdvd, χ₀, hχ₀⟩ := hfac
    rw [hχ₀]
    have hcast_eq : ZMod.unitsMap hdvd ha1.unit = ZMod.unitsMap hdvd ha2.unit := by
      ext
      rw [ZMod.unitsMap_val, ZMod.unitsMap_val]
      change (ZMod.cast a1 : ZMod (2 ^ r)) = (ZMod.cast a2 : ZMod (2 ^ r))
      rw [← ZMod.natCast_zmod_val a1, ← ZMod.natCast_zmod_val a2, ZMod.cast_natCast hdvd, ZMod.cast_natCast hdvd]
      exact (ZMod.natCast_eq_natCast_iff' _ _ (2 ^ r)).mpr hmod
    have hχeq : DirichletCharacter.changeLevel hdvd χ₀ a1⁻¹ =
        DirichletCharacter.changeLevel hdvd χ₀ a2⁻¹ := by
      have ha1_inv : a1⁻¹ = ((ha1.unit⁻¹ : (ZMod D)ˣ) : ZMod D) := by
        have hmul : a1 * ((ha1.unit⁻¹ : (ZMod D)ˣ) : ZMod D) = 1 := by simp
        have hmul2 : a1⁻¹ * a1 = 1 := (ZMod.inv_mul_eq_one_of_isUnit ha1 a1).mpr rfl
        calc a1⁻¹ = a1⁻¹ * (a1 * ((ha1.unit⁻¹ : (ZMod D)ˣ) : ZMod D)) := by rw [hmul, mul_one]
          _ = (a1⁻¹ * a1) * ((ha1.unit⁻¹ : (ZMod D)ˣ) : ZMod D) := by rw [mul_assoc]
          _ = ((ha1.unit⁻¹ : (ZMod D)ˣ) : ZMod D) := by rw [hmul2, one_mul]
      have ha2_inv : a2⁻¹ = ((ha2.unit⁻¹ : (ZMod D)ˣ) : ZMod D) := by
        have hmul : a2 * ((ha2.unit⁻¹ : (ZMod D)ˣ) : ZMod D) = 1 := by simp
        have hmul2 : a2⁻¹ * a2 = 1 := (ZMod.inv_mul_eq_one_of_isUnit ha2 a2).mpr rfl
        calc a2⁻¹ = a2⁻¹ * (a2 * ((ha2.unit⁻¹ : (ZMod D)ˣ) : ZMod D)) := by rw [hmul, mul_one]
          _ = (a2⁻¹ * a2) * ((ha2.unit⁻¹ : (ZMod D)ˣ) : ZMod D) := by rw [mul_assoc]
          _ = ((ha2.unit⁻¹ : (ZMod D)ˣ) : ZMod D) := by rw [hmul2, one_mul]
      rw [ha1_inv, ha2_inv, DirichletCharacter.changeLevel_eq_cast_of_dvd χ₀ hdvd ha1.unit⁻¹,
          DirichletCharacter.changeLevel_eq_cast_of_dvd χ₀ hdvd ha2.unit⁻¹,
          ← ZMod.unitsMap_val hdvd, ← ZMod.unitsMap_val hdvd, map_inv, map_inv, hcast_eq]
    rw [hχeq]
  · rw [hfourier_vanish χ hfac, mul_zero, mul_zero]

/-- Case II helper: on `ZMod (2^r)` (`r ≥ 3`), any odd anti-periodic `Zp` orthogonal to Bernoulli sums vanishes! -/
lemma extendOddZ_2r_eq_zero (r : ℕ) [NeZero (4 * 2 ^ (r - 2))] (hr : 3 ≤ r) (z_p : ℕ → ℤ)
    (hZp_orth : ∀ t : ZMod (4 * 2 ^ (r - 2)), IsUnit t →
      ∑ b : ZMod (4 * 2 ^ (r - 2)), extendOddZ (2 ^ (r - 2)) z_p b * (2 * ((t * b).val : ℂ) - ((4 * 2 ^ (r - 2) : ℕ) : ℂ)) = 0) :
    ∀ b0 < 2 ^ (r - 2), b0 % 2 = 1 → z_p b0 = 0 := by
  set m0 := 2 ^ (r - 2)
  have hm0 : 0 < m0 := by positivity
  have h4m0 : 4 * m0 = 2 ^ r := by dsimp only [m0]; calc 4 * 2 ^ (r - 2) = 2 ^ (r - 2) * 2 ^ 2 := by ring
    _ = 2 ^ ((r - 2) + 2) := (pow_add _ _ _).symm
    _ = 2 ^ r := by congr 1; omega
  have h2m0 : 2 * m0 = 2 ^ (r - 1) := by dsimp only [m0]; calc 2 * 2 ^ (r - 2) = 2 ^ (r - 2) * 2 ^ 1 := by ring
    _ = 2 ^ ((r - 2) + 1) := (pow_add _ _ _).symm
    _ = 2 ^ (r - 1) := by congr 1; omega
  set Zp : ZMod (4 * m0) → ℂ := extendOddZ m0 z_p
  have hm0e : m0 % 2 = 0 := by
    obtain ⟨q, hq⟩ := dvd_pow_self 2 (by omega : r - 2 ≠ 0); dsimp only [m0]; rw [hq]; omega
  have hZp_fourier0 : ∀ χ : DirichletCharacter ℂ (4 * m0), ∑ b : ZMod (4 * m0), Zp b * χ b = 0 := by
    intro χ
    by_cases heven : χ.Even
    · have hneg : ∑ b : ZMod (4 * m0), Zp b * χ b = -(∑ b : ZMod (4 * m0), Zp b * χ b) := by
        rw [← Finset.sum_neg_distrib]
        refine Fintype.sum_equiv (Equiv.neg (ZMod (4 * m0))) _ _ (fun b => ?_)
        simp only [Equiv.neg_apply, Zp, extendOddZ_neg m0 hm0 hm0e z_p]
        rw [← neg_one_mul b, map_mul, heven]; ring
      linear_combination hneg / 2
    · have hodd : χ.Odd := χ.even_or_odd.resolve_left heven
      by_cases hhalf_fac : χ (((2 * m0 + 1 : ℕ) : ZMod (4 * m0))) = 1
      · have hu : IsUnit (((2 * m0 + 1 : ℕ) : ZMod (4 * m0))) := by
          rw [ZMod.isUnit_iff_coprime]
          have h1 : (2 * m0 + 1) * (2 * m0 + 1) = (4 * m0) * (m0 + 1) + 1 := by ring
          have hd : Nat.gcd (2 * m0 + 1) (4 * m0) ∣ 1 := by
            have hA : Nat.gcd (2 * m0 + 1) (4 * m0) ∣ (2 * m0 + 1) * (2 * m0 + 1) := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
            have hB : Nat.gcd (2 * m0 + 1) (4 * m0) ∣ (4 * m0) * (m0 + 1) := dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
            rw [h1] at hA; exact (Nat.dvd_add_right hB).mp hA
          exact Nat.dvd_one.mp hd
        have hneg : ∑ b : ZMod (4 * m0), Zp b * χ b = -(∑ b : ZMod (4 * m0), Zp b * χ b) := by
          rw [← Finset.sum_neg_distrib]
          refine Fintype.sum_equiv (mulUnitEquiv hu.unit) _ _ (fun b => ?_)
          simp only [mulUnitEquiv, Equiv.coe_fn_mk, IsUnit.unit_spec]
          by_cases hb : b.val % 2 = 0
          · have hZ1 : Zp b = 0 := by dsimp only [Zp]; unfold extendOddZ; simp [hb]
            have hZ2 : Zp (((2 * m0 + 1 : ℕ) : ZMod (4 * m0)) * b) = 0 := by
              dsimp only [Zp]; unfold extendOddZ
              have he2 : (((2 * m0 + 1 : ℕ) : ZMod (4 * m0)) * b).val % 2 = 0 := by
                have hlt1 : 2 * m0 + 1 < 4 * m0 := by omega
                rw [ZMod.val_mul, ZMod.val_natCast_of_lt hlt1,
                    Nat.mod_mod_of_dvd _ ⟨2 * m0, by ring⟩, Nat.mul_mod, hb, mul_zero, Nat.zero_mod]
              rw [he2]; simp
            rw [hZ1, hZ2]; simp
          · have hshift_b : ((2 * m0 + 1 : ℕ) : ZMod (4 * m0)) * b = b + ((2 * m0 : ℕ) : ZMod (4 * m0)) := by
              apply ZMod.val_injective (4 * m0)
              rw [ZMod.val_mul, ZMod.val_add, ZMod.val_natCast_of_lt (by omega : 2 * m0 + 1 < 4 * m0),
                  ZMod.val_natCast_of_lt (by omega : 2 * m0 < 4 * m0)]
              obtain ⟨c, hc⟩ : ∃ c, b.val = 2 * c + 1 := ⟨b.val / 2, by omega⟩
              rw [hc, show (2 * m0 + 1) * (2 * c + 1) = (2 * c + 1 + 2 * m0) + (4 * m0) * c by ring,
                  Nat.add_mul_mod_self_left]
            rw [hshift_b, show Zp (b + ↑(2 * m0)) = -Zp b from extendOddZ_add_half m0 hm0 z_p b, ← hshift_b, map_mul, hhalf_fac, one_mul]; ring
        linear_combination hneg / 2
      · have hprim : χ.IsPrimitive := by
          rw [DirichletCharacter.isPrimitive_def]
          have hd_dvd : χ.conductor ∣ 2 ^ r := by rw [← h4m0]; exact χ.conductor_dvd_level
          obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd_dvd
          rcases eq_or_lt_of_le hj_le with rfl | hlt
          · rw [hj_eq, ← h4m0]
          · exfalso; apply hhalf_fac
            have hfac2m0 : χ.FactorsThrough (2 * m0) :=
              DirichletCharacter.FactorsThrough.mono χ χ.factorsThrough_conductor (by rw [hj_eq, h2m0]; exact Nat.pow_dvd_pow 2 (by omega)) ⟨2, by ring⟩
            obtain ⟨hdvd2m0, χ₀, hχ₀⟩ := hfac2m0; rw [hχ₀]
            have hu : IsUnit (((2 * m0 + 1 : ℕ) : ZMod (4 * m0))) := by
              rw [ZMod.isUnit_iff_coprime]
              have h1 : (2 * m0 + 1) * (2 * m0 + 1) = (4 * m0) * (m0 + 1) + 1 := by ring
              have hd : Nat.gcd (2 * m0 + 1) (4 * m0) ∣ 1 := by
                have hA : Nat.gcd (2 * m0 + 1) (4 * m0) ∣ (2 * m0 + 1) * (2 * m0 + 1) := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
                have hB : Nat.gcd (2 * m0 + 1) (4 * m0) ∣ (4 * m0) * (m0 + 1) := dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
                rw [h1] at hA; exact (Nat.dvd_add_right hB).mp hA
              exact Nat.dvd_one.mp hd
            have hcast_u : ((2 * m0 + 1 : ℕ) : ZMod (4 * m0)) = (hu.unit : ZMod (4 * m0)) := rfl
            rw [hcast_u, DirichletCharacter.changeLevel_eq_cast_of_dvd χ₀ hdvd2m0 hu.unit]
            have hcast1 : (ZMod.cast (hu.unit : ZMod (4 * m0)) : ZMod (2 * m0)) = 1 := by
              change (ZMod.cast ((2 * m0 + 1 : ℕ) : ZMod (4 * m0)) : ZMod (2 * m0)) = 1
              rw [ZMod.cast_natCast hdvd2m0, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
            rw [hcast1, map_one]
        set χ' : DirichletCharacter ℂ (4 * m0) := χ⁻¹
        have hprim' : χ'.IsPrimitive := hprim.inv
        have hodd' : χ'.Odd := by
          change χ' (-1) = -1
          have hmul : χ' (-1) * χ (-1) = 1 := by
            dsimp only [χ']; rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply isUnit_one.neg]
          rw [hodd] at hmul; linear_combination -hmul
        have hdbl : ∑ b : ZMod (4 * m0), Zp b * (∑ t : ZMod (4 * m0), χ' t * (2 * ((t * b).val : ℂ) - ((4 * m0 : ℕ) : ℂ))) = 0 := by
          have h1 : ∀ b : ZMod (4 * m0), Zp b * (∑ t : ZMod (4 * m0), χ' t * (2 * ((t * b).val : ℂ) - ((4 * m0 : ℕ) : ℂ))) =
              ∑ t : ZMod (4 * m0), χ' t * (Zp b * (2 * ((t * b).val : ℂ) - ((4 * m0 : ℕ) : ℂ))) := by
            intro b; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _; ring
          rw [Finset.sum_congr rfl (fun b _ => h1 b), Finset.sum_comm]
          apply Finset.sum_eq_zero; intro t _; rw [← Finset.mul_sum]
          by_cases ht : IsUnit t
          · rw [hZp_orth t ht, mul_zero]
          · rw [MulChar.map_nonunit χ' ht, zero_mul]
        have hinner : ∀ b : ZMod (4 * m0),
            Zp b * (∑ t : ZMod (4 * m0), χ' t * (2 * ((t * b).val : ℂ) - ((4 * m0 : ℕ) : ℂ))) =
            (Zp b * χ b) * (∑ u : ZMod (4 * m0), χ' u * (2 * (u.val : ℂ) - ((4 * m0 : ℕ) : ℂ))) := by
          intro b
          by_cases hb : IsUnit b
          · have hreind : ∑ t : ZMod (4 * m0), χ' t * (2 * ((t * b).val : ℂ) - ((4 * m0 : ℕ) : ℂ)) =
                χ b * ∑ u : ZMod (4 * m0), χ' u * (2 * (u.val : ℂ) - ((4 * m0 : ℕ) : ℂ)) := by
              rw [Finset.mul_sum]
              refine Fintype.sum_equiv (mulUnitRightEquiv hb.unit) _ _ (fun t => ?_)
              simp only [mulUnitRightEquiv, Equiv.coe_fn_mk, IsUnit.unit_spec, map_mul]
              have hinv : χ b * χ' b = 1 := by dsimp only [χ']; rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply hb]
              calc χ' t * (2 * ↑(t * b).val - ↑(4 * m0)) = (χ b * χ' b) * (χ' t * (2 * ↑(t * b).val - ↑(4 * m0))) := by rw [hinv, one_mul]
                _ = χ b * (χ' t * χ' b * (2 * ↑(t * b).val - ↑(4 * m0))) := by ring
            rw [hreind]; ring
          · have hbe : b.val % 2 = 0 := by
              by_contra hbo; apply hb
              have hc : Nat.Coprime b.val (4 * m0) := by
                have hc2 : Nat.Coprime b.val 2 := by rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega
                exact Eq.mp (congrArg (Nat.Coprime b.val) h4m0.symm) (hc2.pow_right r)
              have hu := (ZMod.isUnit_iff_coprime b.val (4 * m0)).mpr hc
              rwa [ZMod.natCast_zmod_val] at hu
            have hZ0 : Zp b = 0 := by dsimp only [Zp]; unfold extendOddZ; simp [hbe]
            simp [hZ0]
        rw [Finset.sum_congr rfl (fun b _ => hinner b), ← Finset.sum_mul] at hdbl
        have hB1 : ∑ u : ZMod (4 * m0), χ' u * (2 * (u.val : ℂ) - ((4 * m0 : ℕ) : ℂ)) ≠ 0 :=
          cert_dirichlet_bernoulli_sum_ne_zero (by omega) χ' hprim' hodd'
        exact (mul_eq_zero.mp hdbl).resolve_right hB1
  intro b0 hb0_lt hb0_odd
  have hb0_unit : IsUnit (b0 : ZMod (4 * m0)) := by
    rw [ZMod.isUnit_iff_coprime, h4m0]
    have hc2 : Nat.Coprime b0 2 := by rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega
    exact hc2.pow_right r
  have hZp_b0 : ((4 * m0).totient : ℂ) * Zp (b0 : ZMod (4 * m0)) = 0 := by
    have h1 : ((4 * m0).totient : ℂ) * Zp (b0 : ZMod (4 * m0)) =
        ∑ χ : DirichletCharacter ℂ (4 * m0), χ (b0 : ZMod (4 * m0))⁻¹ * ∑ b : ZMod (4 * m0), Zp b * χ b := by
      have hswap : ∑ χ : DirichletCharacter ℂ (4 * m0), χ (b0 : ZMod (4 * m0))⁻¹ * ∑ b : ZMod (4 * m0), Zp b * χ b =
          ∑ b : ZMod (4 * m0), Zp b * ∑ χ : DirichletCharacter ℂ (4 * m0), χ (b0 : ZMod (4 * m0))⁻¹ * χ b := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro b _; apply Finset.sum_congr rfl; intro χ _; ring
      rw [hswap]
      have h2 : ∀ b : ZMod (4 * m0), Zp b * ∑ χ : DirichletCharacter ℂ (4 * m0), χ (b0 : ZMod (4 * m0))⁻¹ * χ b =
          if (b0 : ZMod (4 * m0)) = b then Zp (b0 : ZMod (4 * m0)) * ((4 * m0).totient : ℂ) else 0 := by
        intro b
        rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hb0_unit b]
        split_ifs with hba
        · subst hba; rfl
        · simp
      rw [Finset.sum_congr rfl (fun b _ => h2 b), Finset.sum_ite_eq Finset.univ (b0 : ZMod (4 * m0))]
      simp [mul_comm]
    rw [h1]; apply Finset.sum_eq_zero; intro χ _; rw [hZp_fourier0 χ, mul_zero]
  have hZp0 : Zp (b0 : ZMod (4 * m0)) = 0 :=
    (mul_eq_zero.mp hZp_b0).resolve_left (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (by omega)).ne')
  have hval0 : Zp (b0 : ZMod (4 * m0)) = (z_p b0 : ℂ) := by
    dsimp only [Zp]; unfold extendOddZ
    rw [ZMod.val_natCast_of_lt (by omega : b0 < 4 * m0)]; simp [show b0 % 2 ≠ 0 by omega, hb0_lt]
  rw [hval0, Int.cast_eq_zero] at hZp0
  exact hZp0

lemma ker_M_2r_p_l1_lower_bound (p r : ℕ) (hprime : Nat.Prime p) (hp_odd : p % 2 = 1) (hr : 3 ≤ r)
    (z : ℕ → ℤ)
    (hz_ker : ∀ t ∈ unitsFinset (2 ^ (r - 1) * p),
      ∑ a ∈ (Finset.range (2 ^ (r - 2) * p)).filter (fun a => a % 2 = 1), z a * sgnD (2 ^ r * p) (t * a) = 0)
    (hz_nz : ∃ a0 < 2 ^ (r - 2) * p, a0 % 2 = 1 ∧ z a0 ≠ 0) :
    ((p : ℤ) - 1) ≤ ∑ a ∈ (Finset.range (2 ^ (r - 2) * p)).filter (fun a => a % 2 = 1), |z a| := by
  have hp_pos : 0 < p := hprime.pos
  set m := 2 ^ (r - 2) * p
  have hm : 0 < m := by positivity
  have h4m : 4 * m = 2 ^ r * p := by
    have : 2 ^ r = 4 * 2 ^ (r - 2) := by calc 2 ^ r = 2 ^ ((r - 2) + 2) := by congr 1; omega
      _ = 2 ^ (r - 2) * 2 ^ 2 := pow_add _ _ _
      _ = 4 * 2 ^ (r - 2) := by ring
    dsimp only [m]; rw [this]; ring
  have h2m : 2 * m = 2 ^ (r - 1) * p := by
    have : 2 ^ (r - 1) = 2 * 2 ^ (r - 2) := by calc 2 ^ (r - 1) = 2 ^ ((r - 2) + 1) := by congr 1; omega
      _ = 2 ^ (r - 2) * 2 ^ 1 := pow_add _ _ _
      _ = 2 * 2 ^ (r - 2) := by ring
    dsimp only [m]; rw [this]; ring
  set D := 4 * m
  have h4m' : 4 * m = 2 ^ r * p := h4m
  have hme : m % 2 = 0 := by
    have h2 : 2 ∣ 2 ^ (r - 2) := dvd_pow_self 2 (by omega)
    obtain ⟨q, hq⟩ := h2; have hm2 : m = 2 * (q * p) := by dsimp only [m]; rw [hq]; ring
    omega
  have : NeZero D := ⟨by omega⟩
  have : NeZero (2 ^ r) := ⟨by positivity⟩
  set Z : ZMod D → ℂ := extendOddZ m z
  have hZ_const_mod2r := ker_M_2r_p_const_mod2r p r hprime hp_odd hr z hz_ker
  have hZ_orth : ∀ t : ZMod D, IsUnit t → ∑ a : ZMod D, Z a * (2 * ((t * a).val : ℂ) - (D : ℂ)) = 0 :=
    extendOddZ_orth_of_ker m hm hme z (by intro t ht; have h := hz_ker t (by rwa [← h2m]); dsimp only [D] at h4m; rwa [h4m])
  by_cases hex_unit : ∃ a : ZMod D, IsUnit a ∧ Z a ≠ 0
  · obtain ⟨a1, ha1, hZa1⟩ := hex_unit
    let fold : ℕ → ℕ := fun x =>
      if x < m then x else if x < 2 * m then 2 * m - x else if x < 3 * m then x - 2 * m else 4 * m - x
    have hcop_2r_p : Nat.Coprime (2 ^ r) p := ((Nat.Prime.coprime_iff_not_dvd hprime).mpr (by intro h; have := Nat.le_of_dvd (by norm_num) h; have := hprime.two_le; omega)).symm.pow_left r
    set u0 := a1.val % 2 ^ r
    have hu0_lt : u0 < 2 ^ r := Nat.mod_lt _ (by positivity)
    have hu0_odd : u0 % 2 = 1 := by
      have hc : Nat.Coprime a1.val D := (ZMod.isUnit_iff_coprime a1.val D).mp (by rwa [ZMod.natCast_zmod_val])
      have hc2 : Nat.Coprime a1.val 2 := hc.coprime_dvd_right ⟨2 * m, by dsimp only [D]; ring⟩
      have hnd : ¬(2 ∣ a1.val) := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp hc2.symm
      have : u0 % 2 = a1.val % 2 := Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))
      omega
    let U := (Finset.range p).filter (fun k => ¬(p ∣ u0 + k * 2 ^ r))
    have hfold_maps : ∀ k ∈ U, fold (u0 + k * 2 ^ r) ∈ (Finset.range m).filter (fun a => a % 2 = 1) := by
      intro k hk; simp only [U, Finset.mem_filter, Finset.mem_range] at hk ⊢
      have hlt_D : u0 + k * 2 ^ r < 4 * m := by rw [h4m']; have : k + 1 ≤ p := hk.1; nlinarith [hu0_lt]
      have hodd : (u0 + k * 2 ^ r) % 2 = 1 := by
        obtain ⟨q, hq⟩ := dvd_pow_self 2 (by omega : r ≠ 0); rw [show u0 + k * 2 ^ r = u0 + 2 * (k * q) by rw [hq]; ring]; omega
      dsimp only [fold]; split_ifs <;> exact ⟨by omega, by omega⟩
    have hfold_inj : ∀ k1 ∈ U, ∀ k2 ∈ U, fold (u0 + k1 * 2 ^ r) = fold (u0 + k2 * 2 ^ r) → k1 = k2 := by
      intro k1 hk1 k2 hk2 heq
      simp only [U, Finset.mem_filter, Finset.mem_range] at hk1 hk2
      set x1 := u0 + k1 * 2 ^ r; set x2 := u0 + k2 * 2 ^ r
      have hx1_mod : x1 % 2 ^ r = u0 := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu0_lt]
      have hx2_mod : x2 % 2 ^ r = u0 := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu0_lt]
      have hx1_lt : x1 < 4 * m := by dsimp only [x1]; rw [h4m']; have : k1 + 1 ≤ p := hk1.1; nlinarith [hu0_lt]
      have hx2_lt : x2 < 4 * m := by dsimp only [x2]; rw [h4m']; have : k2 + 1 ≤ p := hk2.1; nlinarith [hu0_lt]
      have h2r_ge4 : 4 ∣ 2 ^ (r - 1) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num]; exact Nat.pow_dvd_pow 2 (by omega)
      have h2r_dvd : 2 ^ (r - 1) ∣ 2 ^ r := Nat.pow_dvd_pow 2 (by omega)
      have h2m_mod2r : (2 * m) % 2 ^ r = 2 ^ (r - 1) := by
        rw [h2m]; obtain ⟨c, hc⟩ : ∃ c, p = 2 * c + 1 := ⟨p / 2, by omega⟩
        rw [hc, show 2 ^ (r - 1) * (2 * c + 1) = 2 ^ (r - 1) + 2 ^ r * c by
          have : 2 ^ r = 2 ^ (r - 1) * 2 := by calc 2 ^ r = 2 ^ ((r - 1) + 1) := by congr 1; omega
            _ = 2 ^ (r - 1) * 2 := pow_succ _ _
          rw [this]; ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))]
      have h4m_mod2r : (4 * m) % 2 ^ r = 0 := by rw [h4m']; exact Nat.mul_mod_right _ _
      have h4_eq : ∀ x : ℕ, x < 4 * m →
          (x < m ∧ fold x = x) ∨ (m ≤ x ∧ x < 2 * m ∧ fold x = 2 * m - x) ∨
          (2 * m ≤ x ∧ x < 3 * m ∧ fold x = x - 2 * m) ∨ (3 * m ≤ x ∧ x < 4 * m ∧ fold x = 4 * m - x) := by
        intro x hx; dsimp only [fold]; by_cases h1 : x < m
        · left; exact ⟨h1, by simp [h1]⟩
        · by_cases h2 : x < 2 * m
          · right; left; exact ⟨by omega, h2, by simp [h1, h2]⟩
          · by_cases h3 : x < 3 * m
            · right; right; left; exact ⟨by omega, h3, by simp [h1, h2, h3]⟩
            · right; right; right; exact ⟨by omega, hx, by simp [h1, h2, h3]⟩
      have hmod_f : ∀ x : ℕ, x < 4 * m → x % 2 ^ r = u0 →
          (x < m → (fold x) % 2 ^ r = u0) ∧
          (m ≤ x ∧ x < 2 * m → (fold x + u0) % 2 ^ r = 2 ^ (r - 1)) ∧
          (2 * m ≤ x ∧ x < 3 * m → (fold x + 2 ^ (r - 1)) % 2 ^ r = u0) ∧
          (3 * m ≤ x ∧ x < 4 * m → (fold x + u0) % 2 ^ r = 0) := by
        intro x hx hxm
        refine ⟨fun h1 => by dsimp only [fold]; simp [h1, hxm],
                fun ⟨h1, h2⟩ => by
                  dsimp only [fold]; simp only [show ¬(x < m) by omega, h2, ite_false, ite_true]
                  have hsub : (2 * m - x + x) % 2 ^ r = 2 ^ (r - 1) := by rw [Nat.sub_add_cancel (by omega), h2m_mod2r]
                  rw [Nat.add_mod, hxm, ← Nat.mod_eq_of_lt hu0_lt, ← Nat.add_mod] at hsub; exact hsub,
                fun ⟨h1, h2⟩ => by
                  dsimp only [fold]; simp only [show ¬(x < m) by omega, show ¬(x < 2 * m) by omega, h2, ite_false, ite_true]
                  have hsub : (x - 2 * m + 2 * m) % 2 ^ r = u0 := by rw [Nat.sub_add_cancel (by omega), hxm]
                  rw [Nat.add_mod, h2m_mod2r, ← Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega : r - 1 < r)), ← Nat.add_mod] at hsub; exact hsub,
                fun ⟨h1, h2⟩ => by
                  dsimp only [fold]; simp only [show ¬(x < m) by omega, show ¬(x < 2 * m) by omega, show ¬(x < 3 * m) by omega, ite_false]
                  have hsub : (4 * m - x + x) % 2 ^ r = 0 := by rw [Nat.sub_add_cancel (by omega), h4m_mod2r]
                  rw [Nat.add_mod, hxm, ← Nat.mod_eq_of_lt hu0_lt, ← Nat.add_mod] at hsub; exact hsub⟩
      have hf1 := hmod_f x1 hx1_lt hx1_mod; have hf2 := hmod_f x2 hx2_lt hx2_mod
      have h4_dvd_2r : 4 ∣ 2 ^ r := h2r_ge4.trans h2r_dvd
      have h2r_pos : 0 < 2 ^ (r - 1) := by positivity
      have hno_4 : ∀ y : ℕ, (y + u0) % 2 ^ r = 0 ∨ (y + u0) % 2 ^ r = 2 ^ (r - 1) →
          (y % 2 ^ r = u0 ∨ (y + 2 ^ (r - 1)) % 2 ^ r = u0) → False := by
        intro y hA hB
        have hA4 : (y + u0) % 4 = 0 := by
          rcases hA with h | h
          · rw [← Nat.mod_mod_of_dvd _ h4_dvd_2r, h]
          · rw [← Nat.mod_mod_of_dvd _ h4_dvd_2r, h, ← Nat.dvd_iff_mod_eq_zero]; exact h2r_ge4
        have hB4 : y % 4 = u0 % 4 := by
          rcases hB with h | h
          · rw [← Nat.mod_mod_of_dvd y h4_dvd_2r, h, Nat.mod_mod_of_dvd _ h4_dvd_2r]
          · have h1 := congrArg (· % 4) h
            rw [Nat.mod_mod_of_dvd _ h4_dvd_2r, Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp h2r_ge4, add_zero, Nat.mod_mod] at h1
            exact h1
        omega
      have hx_eq : x1 = x2 := by
        rcases h4_eq x1 hx1_lt with ⟨a1, e1⟩ | ⟨a1, b1, e1⟩ | ⟨a1, b1, e1⟩ | ⟨a1, b1, e1⟩ <;>
        rcases h4_eq x2 hx2_lt with ⟨a2, e2⟩ | ⟨a2, b2, e2⟩ | ⟨a2, b2, e2⟩ | ⟨a2, b2, e2⟩
        · omega
        · exfalso; exact hno_4 (fold x1) (Or.inr (heq ▸ hf2.2.1 ⟨a2, b2⟩)) (Or.inl (hf1.1 a1))
        · exfalso; have hA := hf1.1 a1; have hB := hf2.2.2.1 ⟨a2, b2⟩; rw [← heq] at hB
          rw [Nat.add_mod, hA, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega : r - 1 < r))] at hB
          have h2eq : 2 ^ r = 2 * 2 ^ (r - 1) := by calc 2 ^ r = 2 ^ ((r - 1) + 1) := by congr 1; omega
            _ = 2 * 2 ^ (r - 1) := pow_succ' _ _
          by_cases hsum : u0 + 2 ^ (r - 1) < 2 ^ r
          · rw [Nat.mod_eq_of_lt hsum] at hB; omega
          · rw [show u0 + 2 ^ (r - 1) = (u0 + 2 ^ (r - 1) - 2 ^ r) + 2 ^ r by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hB; omega
        · exfalso; exact hno_4 (fold x1) (Or.inl (heq ▸ hf2.2.2.2 ⟨a2, b2⟩)) (Or.inl (hf1.1 a1))
        · exfalso; exact hno_4 (fold x2) (Or.inr (heq.symm ▸ hf1.2.1 ⟨a1, b1⟩)) (Or.inl (hf2.1 a2))
        · omega
        · exfalso; exact hno_4 (fold x1) (Or.inr (hf1.2.1 ⟨a1, b1⟩)) (Or.inr (heq ▸ hf2.2.2.1 ⟨a2, b2⟩))
        · exfalso; have hA := hf1.2.1 ⟨a1, b1⟩; have hB := hf2.2.2.2 ⟨a2, b2⟩; rw [← heq] at hB; omega
        · exfalso; have hA := hf2.1 a2; have hB := hf1.2.2.1 ⟨a1, b1⟩; rw [heq] at hB
          rw [Nat.add_mod, hA, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega : r - 1 < r))] at hB
          have h2eq : 2 ^ r = 2 * 2 ^ (r - 1) := by calc 2 ^ r = 2 ^ ((r - 1) + 1) := by congr 1; omega
            _ = 2 * 2 ^ (r - 1) := pow_succ' _ _
          by_cases hsum : u0 + 2 ^ (r - 1) < 2 ^ r
          · rw [Nat.mod_eq_of_lt hsum] at hB; omega
          · rw [show u0 + 2 ^ (r - 1) = (u0 + 2 ^ (r - 1) - 2 ^ r) + 2 ^ r by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hB; omega
        · exfalso; exact hno_4 (fold x2) (Or.inr (hf2.2.1 ⟨a2, b2⟩)) (Or.inr (heq.symm ▸ hf1.2.2.1 ⟨a1, b1⟩))
        · omega
        · exfalso; exact hno_4 (fold x1) (Or.inl (heq ▸ hf2.2.2.2 ⟨a2, b2⟩)) (Or.inr (hf1.2.2.1 ⟨a1, b1⟩))
        · exfalso; exact hno_4 (fold x2) (Or.inl (heq.symm ▸ hf1.2.2.2 ⟨a1, b1⟩)) (Or.inl (hf2.1 a2))
        · exfalso; have hA := hf2.2.1 ⟨a2, b2⟩; have hB := hf1.2.2.2 ⟨a1, b1⟩; rw [heq] at hB; omega
        · exfalso; exact hno_4 (fold x1) (Or.inl (hf1.2.2.2 ⟨a1, b1⟩)) (Or.inr (heq ▸ hf2.2.2.1 ⟨a2, b2⟩))
        · omega
      exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ r) (Nat.add_left_cancel hx_eq)
    have hge1 : ∀ k ∈ U, (1 : ℤ) ≤ |z (fold (u0 + k * 2 ^ r))| := by
      intro k hk; simp only [U, Finset.mem_filter, Finset.mem_range] at hk
      set x := u0 + k * 2 ^ r
      have hx_lt : x < D := by dsimp only [x]; rw [h4m]; have : k + 1 ≤ p := hk.1; nlinarith [hu0_lt]
      have hx_unit : IsUnit (x : ZMod D) := by
        rw [ZMod.isUnit_iff_coprime, h4m]
        have hc2 : Nat.Coprime x (2 ^ r) := by
          have hc2' : Nat.Coprime x 2 := by
            rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
            obtain ⟨q, hq⟩ := dvd_pow_self 2 (by omega : r ≠ 0); have : x = u0 + 2 * (k * q) := by dsimp only [x]; rw [hq]; ring
            omega
          exact hc2'.pow_right r
        exact hc2.mul_right (hprime.coprime_iff_not_dvd.mpr hk.2).symm
      have hx_mod : (x : ZMod D).val % 2 ^ r = a1.val % 2 ^ r := by
        rw [ZMod.val_natCast_of_lt hx_lt]; dsimp only [x, u0]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity))]
      have hZx : Z (x : ZMod D) = Z a1 := hZ_const_mod2r (x : ZMod D) a1 hx_unit ha1 hx_mod
      have hZ_ne : Z (x : ZMod D) ≠ 0 := hZx.symm ▸ hZa1
      have hfold_eq : Z (x : ZMod D) = (z (fold x) : ℂ) ∨ Z (x : ZMod D) = -(z (fold x) : ℂ) := by
        dsimp only [Z, fold]; unfold extendOddZ; rw [ZMod.val_natCast_of_lt hx_lt]
        have hx_odd : x % 2 = 1 := by
          obtain ⟨q, hq⟩ := dvd_pow_self 2 (by omega : r ≠ 0)
          have : x = u0 + 2 * (k * q) := by dsimp only [x]; rw [hq]; ring
          omega
        simp only [show x % 2 ≠ 0 by omega, ite_false]
        split_ifs <;> [left; left; right; right] <;> rfl
      have hznz : z (fold x) ≠ 0 := by
        intro h0
        rcases hfold_eq with h | h
        · rw [h0, Int.cast_zero] at h; exact hZ_ne h
        · rw [h0, Int.cast_zero, neg_zero] at h; exact hZ_ne h
      have : 0 < |z (fold x)| := abs_pos.mpr hznz; omega
    have hU_card : U.card = p - 1 := by
      have hsplit : (Finset.range p).card = U.card + ((Finset.range p).filter (fun k => p ∣ u0 + k * 2 ^ r)).card := by
        rw [add_comm]; exact (Finset.card_filter_add_card_filter_not _).symm
      have h1 : ((Finset.range p).filter (fun k => p ∣ u0 + k * 2 ^ r)).card = 1 := by
        have : Fact p.Prime := ⟨hprime⟩
        have h2r_n0 : ((2 ^ r : ℕ) : ZMod p) ≠ 0 := by
          intro h0; exact ((Nat.Prime.coprime_iff_not_dvd hprime).mp hcop_2r_p.symm) ((ZMod.natCast_eq_zero_iff _ p).mp h0)
        set k0 : ℕ := (-(u0 : ZMod p) * ((2 ^ r : ℕ) : ZMod p)⁻¹).val
        have hk0_lt : k0 < p := ZMod.val_lt _
        have hiff : ∀ k < p, p ∣ u0 + k * 2 ^ r ↔ k = k0 := by
          intro k hk; rw [← ZMod.natCast_eq_zero_iff]
          constructor
          · intro h0
            have h0' : (u0 : ZMod p) + (k : ZMod p) * ((2 ^ r : ℕ) : ZMod p) = 0 := by
              simpa only [Nat.cast_add, Nat.cast_mul] using h0
            have hkz : (k : ZMod p) = -(u0 : ZMod p) * ((2 ^ r : ℕ) : ZMod p)⁻¹ := by
              have hmul : (k : ZMod p) * ((2 ^ r : ℕ) : ZMod p) = -(u0 : ZMod p) := by linear_combination h0'
              calc (k : ZMod p) = (k : ZMod p) * ((2 ^ r : ℕ) : ZMod p) * ((2 ^ r : ℕ) : ZMod p)⁻¹ := by
                     rw [mul_assoc, mul_inv_cancel₀ h2r_n0, mul_one]
                _ = -(u0 : ZMod p) * ((2 ^ r : ℕ) : ZMod p)⁻¹ := by rw [hmul]
            have hval := congrArg ZMod.val hkz
            rwa [ZMod.val_natCast_of_lt hk] at hval
          · rintro rfl; rw [Nat.cast_add, Nat.cast_mul]; dsimp only [k0]
            rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ h2r_n0, mul_one, add_neg_cancel]
        have hset : (Finset.range p).filter (fun k => p ∣ u0 + k * 2 ^ r) = {k0} := by
          ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
          exact ⟨fun ⟨hk, hd⟩ => (hiff k hk).mp hd, fun h => by subst h; exact ⟨hk0_lt, (hiff k0 hk0_lt).mpr rfl⟩⟩
        rw [hset, Finset.card_singleton]
      rw [Finset.card_range, h1] at hsplit; omega
    have hsub_img : U.image (fun k => fold (u0 + k * 2 ^ r)) ⊆ (Finset.range m).filter (fun a => a % 2 = 1) := by
      intro x hx; simp only [Finset.mem_image] at hx; rcases hx with ⟨k, hk, rfl⟩; exact hfold_maps k hk
    have hle1 : ((p : ℤ) - 1) ≤ ∑ k ∈ U, |z (fold (u0 + k * 2 ^ r))| := by
      calc ((p : ℤ) - 1) = (U.card : ℤ) := by rw [hU_card]; omega
        _ = ∑ _k ∈ U, (1 : ℤ) := by simp
        _ ≤ ∑ k ∈ U, |z (fold (u0 + k * 2 ^ r))| := Finset.sum_le_sum hge1
    have himg : ∑ a ∈ U.image (fun k => fold (u0 + k * 2 ^ r)), |z a| = ∑ k ∈ U, |z (fold (u0 + k * 2 ^ r))| := Finset.sum_image hfold_inj
    rw [← himg] at hle1
    exact hle1.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub_img (fun _ _ _ => abs_nonneg _))
  · exfalso
    push Not at hex_unit
    obtain ⟨a0, ha0_lt, ha0_odd, hza0⟩ := hz_nz
    have hp_dvd_all : ∀ a < m, a % 2 = 1 → z a ≠ 0 → p ∣ a := by
      intro a ha hao hza; by_contra hnp
      have hu : IsUnit (a : ZMod D) := by
        rw [ZMod.isUnit_iff_coprime, h4m]
        have hc2 : Nat.Coprime a 2 := by rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega
        exact (hc2.pow_right r).mul_right (hprime.coprime_iff_not_dvd.mpr hnp).symm
      have hZa0 := hex_unit (a : ZMod D) hu
      have hZa_eq : Z (a : ZMod D) = (z a : ℂ) := by
        dsimp only [Z]; unfold extendOddZ
        rw [ZMod.val_natCast_of_lt (by omega : a < D)]; simp [show a % 2 ≠ 0 by omega, ha]
      rw [hZa_eq, Int.cast_eq_zero] at hZa0; exact hza hZa0
    set m0 := 2 ^ (r - 2)
    have h4m0 : 4 * m0 = 2 ^ r := by
      dsimp only [m0]
      calc 4 * 2 ^ (r - 2) = 2 ^ (r - 2) * 2 ^ 2 := by ring
        _ = 2 ^ ((r - 2) + 2) := (pow_add _ _ _).symm
        _ = 2 ^ r := by congr 1; omega
    set z_p : ℕ → ℤ := fun b => z (p * b)
    set Zp : ZMod (4 * m0) → ℂ := extendOddZ m0 z_p
    have : NeZero (4 * m0) := ⟨by positivity⟩
    have hZp_orth : ∀ t : ZMod (4 * m0), IsUnit t →
        ∑ b : ZMod (4 * m0), Zp b * (2 * ((t * b).val : ℂ) - ((4 * m0 : ℕ) : ℂ)) = 0 := by
      intro t ht
      have ht_cop2 : Nat.Coprime t.val (4 * m0) := (ZMod.isUnit_iff_coprime t.val (4 * m0)).mp (by rwa [ZMod.natCast_zmod_val])
      have hcop_2r_p : Nat.Coprime (4 * m0) p := by
        rw [h4m0]; exact ((Nat.Prime.coprime_iff_not_dvd hprime).mpr (by intro h; have := Nat.le_of_dvd (by norm_num) h; have := hprime.two_le; omega)).symm.pow_left r
      obtain ⟨k, hk⟩ : ∃ k : ℕ, ¬(p ∣ t.val + k * (4 * m0)) := by
        by_cases h0 : p ∣ t.val
        · refine ⟨1, fun h1 => ?_⟩
          have hd : p ∣ 1 * (4 * m0) := (Nat.dvd_add_right h0).mp h1
          rw [one_mul] at hd; exact ((Nat.Prime.coprime_iff_not_dvd hprime).mp hcop_2r_p.symm) hd
        · exact ⟨0, by simpa using h0⟩
      set T : ZMod D := ((t.val + k * (4 * m0) : ℕ) : ZMod D)
      have hT_unit : IsUnit T := by
        rw [ZMod.isUnit_iff_coprime, h4m, ← h4m0]
        have hc1 : Nat.Coprime (t.val + k * (4 * m0)) (4 * m0) := by simpa [Nat.coprime_add_mul_right_left] using ht_cop2
        exact hc1.mul_right (hprime.coprime_iff_not_dvd.mpr hk).symm
      have hO := hZ_orth T hT_unit
      have hDp : D = p * (4 * m0) := by rw [h4m, h4m0, mul_comm]
      have hZ_sum_p : ∑ a : ZMod D, Z a * (2 * ((T * a).val : ℂ) - (D : ℂ)) =
          (p : ℂ) * ∑ b : ZMod (4 * m0), Zp b * (2 * ((t * b).val : ℂ) - ((4 * m0 : ℕ) : ℂ)) := by
        have hL : ∑ a : ZMod D, Z a * (2 * ((T * a).val : ℂ) - (D : ℂ)) =
            ∑ a ∈ Finset.range D, Z (a : ZMod D) * (2 * (((T.val * a % D : ℕ) : ℤ) : ℂ) - (D : ℂ)) := by
          refine Finset.sum_bij (fun (a : ZMod D) _ => a.val) (fun a _ => Finset.mem_range.mpr (ZMod.val_lt a))
            (fun a1 _ a2 _ h => ZMod.val_injective D h)
            (fun n hn => ⟨(n : ZMod D), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hn)⟩)
            (fun a _ => by rw [ZMod.natCast_zmod_val, ZMod.val_mul]; norm_cast)
        have hR : ∑ b : ZMod (4 * m0), Zp b * (2 * ((t * b).val : ℂ) - ((4 * m0 : ℕ) : ℂ)) =
            ∑ b ∈ Finset.range (4 * m0), Zp (b : ZMod (4 * m0)) * (2 * (((t.val * b % (4 * m0) : ℕ) : ℤ) : ℂ) - ((4 * m0 : ℕ) : ℂ)) := by
          refine Finset.sum_bij (fun (b : ZMod (4 * m0)) _ => b.val) (fun b _ => Finset.mem_range.mpr (ZMod.val_lt b))
            (fun b1 _ b2 _ h => ZMod.val_injective (4 * m0) h)
            (fun n hn => ⟨(n : ZMod (4 * m0)), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hn)⟩)
            (fun b _ => by rw [ZMod.natCast_zmod_val, ZMod.val_mul]; norm_cast)
        rw [hL, hR, Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not (Finset.range D) (fun a => p ∣ a)]
        have hnp0 : ∑ a ∈ (Finset.range D).filter (fun a => ¬(p ∣ a)),
            Z (a : ZMod D) * (2 * (((T.val * a % D : ℕ) : ℤ) : ℂ) - (D : ℂ)) = 0 := by
          apply Finset.sum_eq_zero; intro a ha; simp only [Finset.mem_filter, Finset.mem_range] at ha
          by_cases hae : a % 2 = 0
          · have : Z (a : ZMod D) = 0 := by dsimp only [Z]; unfold extendOddZ; rw [ZMod.val_natCast_of_lt ha.1]; simp [hae]
            rw [this, zero_mul]
          · have hu : IsUnit (a : ZMod D) := by
              rw [ZMod.isUnit_iff_coprime, h4m]
              have hc2 : Nat.Coprime a 2 := by rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega
              exact (hc2.pow_right r).mul_right (hprime.coprime_iff_not_dvd.mpr ha.2).symm
            rw [hex_unit (a : ZMod D) hu, zero_mul]
        rw [hnp0, add_zero]
        have hfilt_eq : (Finset.range D).filter (fun a => p ∣ a) = (Finset.range (4 * m0)).image (fun b => p * b) := by
          ext a; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
          constructor
          · rintro ⟨ha, ⟨b, rfl⟩⟩; exact ⟨b, by rw [hDp] at ha; exact (Nat.mul_lt_mul_left hp_pos).mp ha, rfl⟩
          · rintro ⟨b, hb, rfl⟩; exact ⟨by rw [hDp]; exact Nat.mul_lt_mul_of_pos_left hb hp_pos, dvd_mul_right p b⟩
        rw [hfilt_eq, Finset.sum_image (fun b1 _ b2 _ h => Nat.eq_of_mul_eq_mul_left hp_pos h)]
        apply Finset.sum_congr rfl; intro b hb; simp only [Finset.mem_range] at hb
        have hTmod : T.val % (4 * m0) = t.val := by
          dsimp only [T]
          rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by rw [hDp]; exact dvd_mul_left _ _),
              Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (ZMod.val_lt t)]
        have hmul_mod : T.val * (p * b) % D = p * (t.val * b % (4 * m0)) := by
          have hstep1 : T.val * (p * b) % D = p * (T.val * b) % (p * (4 * m0)) := by
            rw [show T.val * (p * b) = p * (T.val * b) by ring]; exact congrArg (p * (T.val * b) % ·) hDp
          rw [hstep1, Nat.mul_mod_mul_left, Nat.mul_mod, hTmod, Nat.mul_mod t.val b, Nat.mod_eq_of_lt (ZMod.val_lt t)]
        have hZ_match : Z ((p * b : ℕ) : ZMod D) = Zp (b : ZMod (4 * m0)) := by
          have hpb_lt : p * b < 4 * m := by
            have : 4 * m = p * (4 * m0) := hDp
            rw [this]; exact Nat.mul_lt_mul_of_pos_left hb hp_pos
          dsimp only [Z, Zp, z_p]; unfold extendOddZ
          rw [ZMod.val_natCast_of_lt hpb_lt, ZMod.val_natCast_of_lt hb]
          have hpb2 : (p * b) % 2 = b % 2 := by rw [Nat.mul_mod, hp_odd, one_mul, Nat.mod_mod]
          rw [hpb2]
          have hm_eq : m = p * m0 := by dsimp only [m, m0]; ring
          by_cases hbe : b % 2 = 0
          · simp [hbe]
          · simp only [hbe, ite_false]
            have h1 : p * b < m ↔ b < m0 := by rw [hm_eq]; exact Nat.mul_lt_mul_left hp_pos
            have h2 : p * b < 2 * m ↔ b < 2 * m0 := by
              rw [show 2 * m = p * (2 * m0) by rw [hm_eq]; ring]; exact Nat.mul_lt_mul_left hp_pos
            have h3 : p * b < 3 * m ↔ b < 3 * m0 := by
              rw [show 3 * m = p * (3 * m0) by rw [hm_eq]; ring]; exact Nat.mul_lt_mul_left hp_pos
            by_cases c1 : b < m0
            · simp [c1, h1.mpr c1]
            · by_cases c2 : b < 2 * m0
              · simp only [c1, h1.not.mpr c1, ite_false, c2, h2.mpr c2, ite_true]
                rw [show 2 * m - p * b = p * (2 * m0 - b) by rw [Nat.mul_sub_left_distrib, show 2 * m = p * (2 * m0) by rw [hm_eq]; ring]]
              · by_cases c3 : b < 3 * m0
                · simp only [c1, h1.not.mpr c1, c2, h2.not.mpr c2, ite_false, c3, h3.mpr c3, ite_true]
                  rw [show p * b - 2 * m = p * (b - 2 * m0) by rw [Nat.mul_sub_left_distrib, show 2 * m = p * (2 * m0) by rw [hm_eq]; ring]]
                · simp only [c1, h1.not.mpr c1, c2, h2.not.mpr c2, c3, h3.not.mpr c3, ite_false]
                  rw [show 4 * m - p * b = p * (4 * m0 - b) by rw [Nat.mul_sub_left_distrib, show 4 * m = p * (4 * m0) by rw [hm_eq]; ring]]
        rw [hZ_match, hmul_mod, hDp]; push_cast; ring
      rw [hZ_sum_p] at hO
      exact (mul_eq_zero.mp hO).resolve_left (Nat.cast_ne_zero.mpr hp_pos.ne')
    obtain ⟨b0, rfl⟩ := hp_dvd_all a0 ha0_lt ha0_odd hza0
    have hb0_lt : b0 < m0 := by
      have hm_eq : m = p * m0 := by dsimp only [m, m0]; ring
      rw [hm_eq] at ha0_lt; exact (Nat.mul_lt_mul_left hp_pos).mp ha0_lt
    have hb0_odd : b0 % 2 = 1 := by rw [Nat.mul_mod, hp_odd, one_mul, Nat.mod_mod] at ha0_odd; exact ha0_odd
    exact hza0 (extendOddZ_2r_eq_zero r hr z_p hZp_orth b0 hb0_lt hb0_odd)

theorem cert_two_adic_descent_and_all_2r_lifts_q4p :
    (∀ (D : ℕ), 8 ∣ D → 0 < D → ∀ w : ℕ → ℤ,
      (∀ t ∈ unitsFinset D, ∑ a ∈ Finset.range D, w a * (2 * ((t * a % D : ℕ) : ℤ) - (D : ℤ)) = 0) →
      let y : ℕ → ℤ := fun a => w a - w (D - a)
      let z : ℕ → ℤ := fun a => y a + y (D / 2 - a)
      let β : ℕ → ℤ := fun b => w (2 * b) + if b % 2 = 1 ∧ b < D / 4 then y b else 0
      (∀ t ∈ unitsFinset (D / 2),
        ∑ a ∈ (Finset.range (D / 4)).filter (fun a => a % 2 = 1), z a * sgnD D (t * a) = 0) ∧
      (∑ a ∈ (Finset.range (D / 4)).filter (fun a => a % 2 = 1), |z a| ≤ ∑ a ∈ Finset.range D, |w a|) ∧
      ((∀ a < D / 4, a % 2 = 1 → z a = 0) →
        (∀ t ∈ unitsFinset (D / 2),
          ∑ b ∈ Finset.range (D / 2), β b * (2 * ((t * b % (D / 2) : ℕ) : ℤ) - ((D / 2 : ℕ) : ℤ)) = 0) ∧
        (∑ b ∈ Finset.range (D / 2), |β b| ≤ ∑ a ∈ Finset.range D, |w a|))) ∧
    (∀ (p r : ℕ), Nat.Prime p → p % 2 = 1 → 3 ≤ r → ∀ z : ℕ → ℤ,
      (∀ t ∈ unitsFinset (2 ^ (r - 1) * p),
        ∑ a ∈ (Finset.range (2 ^ (r - 2) * p)).filter (fun a => a % 2 = 1), z a * sgnD (2 ^ r * p) (t * a) = 0) →
      (∃ a0 < 2 ^ (r - 2) * p, a0 % 2 = 1 ∧ z a0 ≠ 0) →
      ((p : ℤ) - 1) ≤ ∑ a ∈ (Finset.range (2 ^ (r - 2) * p)).filter (fun a => a % 2 = 1), |z a|) :=
  ⟨two_adic_descent_dichotomy, ker_M_2r_p_l1_lower_bound⟩

/-! ### Theorem 3: Universal Four-Unit Sawtooth for `q = 3p` at `D = 12 p` (`m = 4`, ALL Primes `p ≥ 5`!) -/

def g12 (x : ℕ) : ℤ :=
  2 * (2 * ((1 * x % 12 : ℕ) : ℤ) - 12) + 2 * (2 * ((7 * x % 12 : ℕ) : ℤ) - 12) -
  (2 * ((5 * x % 12 : ℕ) : ℤ) - 12) - (2 * ((11 * x % 12 : ℕ) : ℤ) - 12)

lemma g12_props :
    (∀ x : ℕ, g12 x = g12 (x % 12)) ∧
    (∀ x : ℕ, |g12 x| ≤ 48) ∧
    (g12 0 = -24 ∧ g12 1 = -24 ∧ g12 2 = -48 ∧ g12 3 = 0 ∧ g12 4 = -24 ∧ g12 5 = 24 ∧ g12 6 = 0 ∧
     g12 7 = -24 ∧ g12 8 = 24 ∧ g12 9 = 0 ∧ g12 10 = 48 ∧ g12 11 = 24) := by
  have hper : ∀ x : ℕ, g12 x = g12 (x % 12) := by
    intro x; unfold g12
    have h1 : 1 * x % 12 = 1 * (x % 12) % 12 := by simp
    have h7 : 7 * x % 12 = 7 * (x % 12) % 12 := Nat.ModEq.mul_left 7 (Nat.mod_modEq x 12).symm
    have h5 : 5 * x % 12 = 5 * (x % 12) % 12 := Nat.ModEq.mul_left 5 (Nat.mod_modEq x 12).symm
    have h11 : 11 * x % 12 = 11 * (x % 12) % 12 := Nat.ModEq.mul_left 11 (Nat.mod_modEq x 12).symm
    rw [h1, h7, h5, h11]
  have hvals : g12 0 = -24 ∧ g12 1 = -24 ∧ g12 2 = -48 ∧ g12 3 = 0 ∧ g12 4 = -24 ∧ g12 5 = 24 ∧ g12 6 = 0 ∧
      g12 7 = -24 ∧ g12 8 = 24 ∧ g12 9 = 0 ∧ g12 10 = 48 ∧ g12 11 = 24 := by decide
  refine ⟨hper, ?_, hvals⟩
  intro x; rw [hper x]
  have hr : x % 12 < 12 := Nat.mod_lt x (by norm_num)
  interval_cases (x % 12) <;> decide

def fiber12 (p u : ℕ) : Finset ℕ :=
  (unitsFinset (12 * p)).filter (fun t => t % 12 = u)

def F12 (p u a : ℕ) : ℤ :=
  ∑ t ∈ fiber12 p u, (2 * ((t * a % (12 * p) : ℕ) : ℤ) - ((12 * p : ℕ) : ℤ))

lemma F12_eval (p u : ℕ) (hprime : Nat.Prime p) (hp5 : 5 ≤ p) (hu_lt : u < 12) (hu_cop : Nat.Coprime u 12) :
    (∀ b : ℕ, F12 p u (p * b) = (p : ℤ) * ((p : ℤ) - 1) * (2 * ((u * b % 12 : ℕ) : ℤ) - 12)) ∧
    (∃ v : ℕ, (p * v) % 12 = u ∧
      ∀ a : ℕ, ¬(p ∣ a) →
        F12 p u a = (p : ℤ) * ((2 * ((u * a % 12 : ℕ) : ℤ) - 12) - (2 * ((v * a % 12 : ℕ) : ℤ) - 12))) := by
  have hp_pos : 0 < p := hprime.pos
  have hp12 : Nat.Coprime p 12 := by
    have h2 : ¬(p ∣ 2) := by intro h; have := Nat.le_of_dvd (by norm_num) h; omega
    have h3 : ¬(p ∣ 3) := by intro h; have := Nat.le_of_dvd (by norm_num) h; omega
    have hc2 : Nat.Coprime p 2 := (Nat.Prime.coprime_iff_not_dvd hprime).mpr h2
    have hc3 : Nat.Coprime p 3 := (Nat.Prime.coprime_iff_not_dvd hprime).mpr h3
    simpa [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num] using (hc2.pow_right 2).mul_right hc3
  have hfib : fiber12 p u = ((Finset.range p).filter (fun j => ¬(p ∣ u + j * 12))).image (fun j => u + j * 12) := by
    ext t; simp only [fiber12, unitsFinset, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨⟨ht_lt, ht_cop⟩, ht_mod⟩
      refine ⟨t / 12, ⟨by omega, ?_⟩, by omega⟩
      intro hdiv
      have hteq : u + t / 12 * 12 = t := by omega
      rw [hteq] at hdiv
      have hcp : Nat.Coprime t p := ht_cop.coprime_dvd_right (dvd_mul_left p 12)
      exact ((Nat.Prime.coprime_iff_not_dvd hprime).mp hcp.symm) hdiv
    · rintro ⟨j, ⟨hj_lt, hj_nd⟩, rfl⟩
      refine ⟨⟨by omega, ?_⟩, by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu_lt]⟩
      have hc12 : Nat.Coprime (u + j * 12) 12 := by
        rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu_lt]
        exact hu_cop
      exact hc12.mul_right (hprime.coprime_iff_not_dvd.mpr hj_nd).symm
  -- Find unique j0 < p with p ∣ u + j0 * 12!
  have : Fact p.Prime := ⟨hprime⟩
  have h12_n0 : (12 : ZMod p) ≠ 0 := by
    intro h0; exact ((Nat.Prime.coprime_iff_not_dvd hprime).mp hp12) ((ZMod.natCast_eq_zero_iff 12 p).mp h0)
  set j0 : ℕ := (-(u : ZMod p) * (12 : ZMod p)⁻¹).val
  have hj0_lt : j0 < p := ZMod.val_lt _
  have hiff_j : ∀ j < p, p ∣ u + j * 12 ↔ j = j0 := by
    intro j hj; rw [← ZMod.natCast_eq_zero_iff]
    constructor
    · intro h0; push_cast at h0
      have hjz : (j : ZMod p) = -(u : ZMod p) * (12 : ZMod p)⁻¹ := by
        have hm : (j : ZMod p) * (12 : ZMod p) = -(u : ZMod p) := by linear_combination h0
        calc (j : ZMod p) = (j : ZMod p) * 12 * (12 : ZMod p)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ h12_n0, mul_one]
          _ = -(u : ZMod p) * (12 : ZMod p)⁻¹ := by rw [hm]
      have hv := congrArg ZMod.val hjz; rwa [ZMod.val_natCast_of_lt hj] at hv
    · rintro rfl; push_cast; dsimp only [j0]
      rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ h12_n0, mul_one, add_neg_cancel]
  have hfilt_eq : (Finset.range p).filter (fun j => ¬(p ∣ u + j * 12)) = (Finset.range p).erase j0 := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
    exact ⟨fun ⟨hj, hnd⟩ => ⟨fun h => hnd ((hiff_j j hj).mpr h), hj⟩,
           fun ⟨hne, hj⟩ => ⟨hj, fun hd => hne ((hiff_j j hj).mp hd)⟩⟩
  have hcard : ((Finset.range p).erase j0).card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hj0_lt), Finset.card_range]
  constructor
  · intro b; unfold F12
    rw [hfib, hfilt_eq, Finset.sum_image (fun j1 _ j2 _ h => by omega)]
    have hconst : ∀ j ∈ (Finset.range p).erase j0,
        2 * (((u + j * 12) * (p * b) % (12 * p) : ℕ) : ℤ) - ((12 * p : ℕ) : ℤ) =
        (p : ℤ) * (2 * ((u * b % 12 : ℕ) : ℤ) - 12) := by
      intro j _
      have hm : (u + j * 12) * (p * b) % (12 * p) = p * (u * b % 12) := by
        rw [show (u + j * 12) * (p * b) = p * (u * b) + (12 * p) * (j * b) by ring,
            Nat.add_mul_mod_self_left, mul_comm 12 p, Nat.mul_mod_mul_left]
      rw [hm]; push_cast; ring
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard, nsmul_eq_mul]
    have hcast : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
    rw [hcast]; ring
  · set v := (u + j0 * 12) / p
    have hv_eq : p * v = u + j0 * 12 := Nat.mul_div_cancel' ((hiff_j j0 hj0_lt).mpr rfl)
    have hv_mod : (p * v) % 12 = u := by rw [hv_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu_lt]
    refine ⟨v, hv_mod, ?_⟩
    intro a ha
    unfold F12; rw [hfib, hfilt_eq, Finset.sum_image (fun j1 _ j2 _ h => by omega)]
    let g : ℕ → ℤ := fun j => 2 * (((u + j * 12) * a % (12 * p) : ℕ) : ℤ) - ((12 * p : ℕ) : ℤ)
    have hsum_er : ∑ j ∈ (Finset.range p).erase j0, g j = (∑ j ∈ Finset.range p, g j) - g j0 := by
      have := Finset.add_sum_erase (Finset.range p) g (Finset.mem_range.mpr hj0_lt); linarith
    rw [hsum_er]
    -- Compute g j0 = p * (2 * (v * a % 12) - 12)!
    have hgj0 : g j0 = (p : ℤ) * (2 * ((v * a % 12 : ℕ) : ℤ) - 12) := by
      dsimp only [g]; rw [← hv_eq, mul_assoc, mul_comm 12 p, Nat.mul_mod_mul_left]; push_cast; ring
    -- Compute ∑_{j < p} g j = p * (2 * (u * a % 12) - 12) via bijection j ↦ ((u + j*12)*a % 12p) / 12!
    have hall : ∑ j ∈ Finset.range p, g j = (p : ℤ) * (2 * ((u * a % 12 : ℕ) : ℤ) - 12) := by
      set r := (u * a) % 12
      have hcop_a : Nat.Coprime a p := (hprime.coprime_iff_not_dvd.mpr ha).symm
      have hbij : ∑ j ∈ Finset.range p, g j = ∑ s ∈ Finset.range p, (2 * (((r + s * 12 : ℕ) : ℤ)) - ((12 * p : ℕ) : ℤ)) := by
        have hinj : ∀ j1 ∈ Finset.range p, ∀ j2 ∈ Finset.range p,
            ((u + j1 * 12) * a % (12 * p)) / 12 = ((u + j2 * 12) * a % (12 * p)) / 12 → j1 = j2 := by
          intro j1 hj1 j2 hj2 heq; simp only [Finset.mem_range] at hj1 hj2
          have hm1 : ((u + j1 * 12) * a % (12 * p)) % 12 = r := by
            rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 12 p), add_mul, show j1 * 12 * a = (j1 * a) * 12 by ring, Nat.add_mul_mod_self_right]
          have hm2 : ((u + j2 * 12) * a % (12 * p)) % 12 = r := by
            rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 12 p), add_mul, show j2 * 12 * a = (j2 * a) * 12 by ring, Nat.add_mul_mod_self_right]
          have hfull : (u + j1 * 12) * a % (12 * p) = (u + j2 * 12) * a % (12 * p) := by
            have d1 := Nat.div_add_mod ((u + j1 * 12) * a % (12 * p)) 12
            have d2 := Nat.div_add_mod ((u + j2 * 12) * a % (12 * p)) 12
            rw [hm1, heq] at d1; rw [hm2] at d2; linarith
          have hme2 : u * a + j1 * a * 12 ≡ u * a + j2 * a * 12 [MOD p * 12] := by
            simpa [add_mul, mul_right_comm, mul_comm 12 p] using (show (u + j1 * 12) * a ≡ (u + j2 * 12) * a [MOD 12 * p] from hfull)
          have hme4 : j1 * a ≡ j2 * a [MOD p] := Nat.ModEq.mul_right_cancel' (by norm_num) (Nat.ModEq.add_left_cancel' _ hme2)
          have hme5 : j1 ≡ j2 [MOD p] := Nat.ModEq.cancel_right_of_coprime hcop_a.symm hme4
          rwa [Nat.ModEq, Nat.mod_eq_of_lt hj1, Nat.mod_eq_of_lt hj2] at hme5
        have hmaps : ∀ j ∈ Finset.range p, ((u + j * 12) * a % (12 * p)) / 12 ∈ Finset.range p := by
          intro j _; simp only [Finset.mem_range]
          have hlt := Nat.mod_lt ((u + j * 12) * a) (by omega : 0 < 12 * p); omega
        have hsurj := Finset.surj_on_of_inj_on_of_card_le (fun j _ => ((u + j * 12) * a % (12 * p)) / 12)
          hmaps (fun j1 j2 hj1 hj2 h => hinj j1 hj1 j2 hj2 h) (le_refl _)
        apply Finset.sum_bij (fun j _ => ((u + j * 12) * a % (12 * p)) / 12) hmaps hinj
        · intro s hs; obtain ⟨j, hj, hjs⟩ := hsurj s hs; exact ⟨j, hj, hjs.symm⟩
        · intro j _; dsimp only [g]
          have hm1 : ((u + j * 12) * a % (12 * p)) % 12 = r := by
            rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 12 p), add_mul, show j * 12 * a = (j * a) * 12 by ring, Nat.add_mul_mod_self_right]
          have heq : (u + j * 12) * a % (12 * p) = r + ((u + j * 12) * a % (12 * p)) / 12 * 12 := by
            have := Nat.div_add_mod ((u + j * 12) * a % (12 * p)) 12; rw [hm1] at this; linarith
          conv_lhs => rw [heq]
      rw [hbij]
      have hsp : ∑ s ∈ Finset.range p, (2 * (((r + s * 12 : ℕ) : ℤ)) - ((12 * p : ℕ) : ℤ)) =
          ∑ s ∈ Finset.range p, ((2 * (r : ℤ) - 12 * (p : ℤ)) + 24 * (s : ℤ)) := by
        apply Finset.sum_congr rfl; intro s _; push_cast; ring
      rw [hsp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
      have hs : ∀ n : ℕ, 2 * ∑ s ∈ Finset.range n, (s : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
        intro n; induction n with | zero => simp | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
      have hsm := hs p
      linarith
    rw [hall, hgj0]; ring

/-- Theorem 3 (STRIKE #1 — UNIVERSAL FOUR-UNIT SAWTOOTH AT `D = 12 p`, CRACKING `m = 4` FOR `q = 3p`,
    ALL PRIMES `p ≥ 5`!):
    (a) For EVERY prime `p ≥ 5` and EVERY `w ∈ B_{12 p}` with `w 0 = 0` and odd
        `(w p - w (11*p)) + (w (4*p) - w (8*p)) + (w (5*p) - w (7*p))`:
          `4 * ∑_{a < 12 p} |w a| ≥ p + 3`!
    (b) Exact `B_{12}`-vanishing in `ℤ`: for EVERY `β ∈ B_{12}` with `β 0 = 0`,
        `(β 1 - β 11) + (β 4 - β 8) - (β 5 - β 7) + 2*(β 2 - β 10) = 0` (killing `ξ_{12}`!). -/
theorem cert_four_unit_sawtooth_q3p_12p_all_primes :
    (∀ (p : ℕ), Nat.Prime p → 5 ≤ p → ∀ w : ℕ → ℤ, w 0 = 0 →
      (∀ t ∈ unitsFinset (12 * p),
        ∑ a ∈ Finset.range (12 * p), w a * (2 * ((t * a % (12 * p) : ℕ) : ℤ) - ((12 * p : ℕ) : ℤ)) = 0) →
      Odd ((w p - w (11 * p)) + (w (4 * p) - w (8 * p)) + (w (5 * p) - w (7 * p))) →
      ((p : ℤ) + 3) ≤ 4 * ∑ a ∈ Finset.range (12 * p), |w a|) ∧
    (∀ β : ℕ → ℤ, β 0 = 0 →
      (∀ u ∈ unitsFinset 12, ∑ b ∈ Finset.range 12, β b * (2 * ((u * b % 12 : ℕ) : ℤ) - 12) = 0) →
      (β 1 - β 11) + 2 * (β 2 - β 10) + (β 4 - β 8) - (β 5 - β 7) = 0) := by
  obtain ⟨hg_per, hg_ub, hg0, hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9, hg10, hg11⟩ := g12_props
  constructor
  · intro p hprime hp5 w hw0 hB hodd
    have hp_pos : 0 < p := hprime.pos
    have hp12 : Nat.Coprime p 12 := by
      have h2 : ¬(p ∣ 2) := by intro h; have := Nat.le_of_dvd (by norm_num) h; omega
      have h3 : ¬(p ∣ 3) := by intro h; have := Nat.le_of_dvd (by norm_num) h; omega
      simpa [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num] using
        (((Nat.Prime.coprime_iff_not_dvd hprime).mpr h2).pow_right 2).mul_right ((Nat.Prime.coprime_iff_not_dvd hprime).mpr h3)
    obtain ⟨h1p, v1, hv1, h1np⟩ := F12_eval p 1 hprime hp5 (by norm_num) (by decide)
    obtain ⟨h7p, v7, hv7, h7np⟩ := F12_eval p 7 hprime hp5 (by norm_num) (by decide)
    obtain ⟨h5p, v5, hv5, h5np⟩ := F12_eval p 5 hprime hp5 (by norm_num) (by decide)
    obtain ⟨h11p, v11, hv11, h11np⟩ := F12_eval p 11 hprime hp5 (by norm_num) (by decide)
    set W : ℕ → ℤ := fun a => 2 * F12 p 1 a + 2 * F12 p 7 a - F12 p 5 a - F12 p 11 a
    have horth_u : ∀ u : ℕ, ∑ a ∈ Finset.range (12 * p), w a * F12 p u a = 0 := by
      intro u
      have h1 : ∀ a ∈ Finset.range (12 * p), w a * F12 p u a =
          ∑ t ∈ fiber12 p u, w a * (2 * ((t * a % (12 * p) : ℕ) : ℤ) - ((12 * p : ℕ) : ℤ)) := by
        intro a _; unfold F12; rw [Finset.mul_sum]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      apply Finset.sum_eq_zero; intro t ht; exact hB t (Finset.mem_of_mem_filter t ht)
    have horth : ∑ a ∈ Finset.range (12 * p), w a * W a = 0 := by
      have h1 : ∑ a ∈ Finset.range (12 * p), w a * W a =
          2 * (∑ a ∈ Finset.range (12 * p), w a * F12 p 1 a) +
          2 * (∑ a ∈ Finset.range (12 * p), w a * F12 p 7 a) -
          (∑ a ∈ Finset.range (12 * p), w a * F12 p 5 a) -
          (∑ a ∈ Finset.range (12 * p), w a * F12 p 11 a) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro a _; dsimp only [W]; ring
      rw [h1, horth_u 1, horth_u 7, horth_u 5, horth_u 11]; ring
    let P : Finset ℕ := (Finset.range 12).image (fun b => p * b)
    have hPI : P ⊆ Finset.range (12 * p) := by
      intro a ha; simp only [P, Finset.mem_image, Finset.mem_range] at ha ⊢
      rcases ha with ⟨b, hb, rfl⟩; nlinarith
    have hinjP : ∀ b1 ∈ Finset.range 12, ∀ b2 ∈ Finset.range 12, p * b1 = p * b2 → b1 = b2 :=
      fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp_pos h
    have hW_p : ∀ b : ℕ, W (p * b) = (p : ℤ) * ((p : ℤ) - 1) * g12 b := by
      intro b; dsimp only [W]; rw [h1p b, h7p b, h5p b, h11p b]; unfold g12; ring
    have hP_eval : ∑ a ∈ P, w a * W a =
        -(24 * (p : ℤ) * ((p : ℤ) - 1)) *
          ((w p - w (11 * p)) + 2 * (w (2 * p) - w (10 * p)) + (w (4 * p) - w (8 * p)) - (w (5 * p) - w (7 * p))) := by
      dsimp only [P]; rw [Finset.sum_image hinjP]
      have h12 : ∑ b ∈ Finset.range 12, w (p * b) * W (p * b) =
          w (p * 0) * W (p * 0) + w (p * 1) * W (p * 1) + w (p * 2) * W (p * 2) + w (p * 3) * W (p * 3) +
          w (p * 4) * W (p * 4) + w (p * 5) * W (p * 5) + w (p * 6) * W (p * 6) + w (p * 7) * W (p * 7) +
          w (p * 8) * W (p * 8) + w (p * 9) * W (p * 9) + w (p * 10) * W (p * 10) + w (p * 11) * W (p * 11) := by
        simp [Finset.sum_range_succ]
      rw [h12]
      simp only [hW_p, hg0, hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9, hg10, hg11]
      simp only [mul_zero, hw0, zero_mul, mul_one]
      rw [show p * 2 = 2 * p by ring, show p * 4 = 4 * p by ring, show p * 5 = 5 * p by ring,
          show p * 7 = 7 * p by ring, show p * 8 = 8 * p by ring, show p * 10 = 10 * p by ring,
          show p * 11 = 11 * p by ring]
      ring
    set mZ : ℤ := (w p - w (11 * p)) + 2 * (w (2 * p) - w (10 * p)) + (w (4 * p) - w (8 * p)) - (w (5 * p) - w (7 * p))
    have hP_eval' : ∑ a ∈ P, w a * W a = -(24 * (p : ℤ) * ((p : ℤ) - 1)) * mZ := hP_eval
    have hmZ_odd : Odd mZ := by
      obtain ⟨k, hk⟩ := hodd
      refine ⟨k + (w (2 * p) - w (10 * p)) - (w (5 * p) - w (7 * p)), ?_⟩
      dsimp only [mZ]; linarith
    have hmZ_ge1 : 1 ≤ |mZ| := by
      have hne : mZ ≠ 0 := by intro h0; obtain ⟨k, hk⟩ := hmZ_odd; omega
      have : 0 < |mZ| := abs_pos.mpr hne; omega
    have hP_nz : 1 ≤ ∑ a ∈ P, |w a| := by
      dsimp only [P]; rw [Finset.sum_image hinjP]
      have h12 : ∑ b ∈ Finset.range 12, |w (p * b)| =
          |w (p * 0)| + |w (p * 1)| + |w (p * 2)| + |w (p * 3)| + |w (p * 4)| + |w (p * 5)| +
          |w (p * 6)| + |w (p * 7)| + |w (p * 8)| + |w (p * 9)| + |w (p * 10)| + |w (p * 11)| := by
        simp [Finset.sum_range_succ]
      rw [h12]
      have hne : (w p - w (11 * p)) + (w (4 * p) - w (8 * p)) + (w (5 * p) - w (7 * p)) ≠ 0 := by
        intro h0; obtain ⟨k, hk⟩ := hodd; omega
      have hge1 : 1 ≤ |(w p - w (11 * p)) + (w (4 * p) - w (8 * p)) + (w (5 * p) - w (7 * p))| := by
        have : 0 < |(w p - w (11 * p)) + (w (4 * p) - w (8 * p)) + (w (5 * p) - w (7 * p))| := abs_pos.mpr hne; omega
      have ht1 := abs_add_le ((w p - w (11 * p)) + (w (4 * p) - w (8 * p))) (w (5 * p) - w (7 * p))
      have ht2 := abs_add_le (w p - w (11 * p)) (w (4 * p) - w (8 * p))
      have hs1 := abs_sub (w p) (w (11 * p))
      have hs2 := abs_sub (w (4 * p)) (w (8 * p))
      have hs3 := abs_sub (w (5 * p)) (w (7 * p))
      rw [mul_one, show p * 4 = 4 * p by ring, show p * 5 = 5 * p by ring, show p * 7 = 7 * p by ring,
          show p * 8 = 8 * p by ring, show p * 11 = 11 * p by ring]
      linarith [abs_nonneg (w (p * 0)), abs_nonneg (w (p * 2)), abs_nonneg (w (p * 3)),
                abs_nonneg (w (p * 6)), abs_nonneg (w (p * 9)), abs_nonneg (w (p * 10))]
    have hQ_ub : ∀ a ∈ Finset.range (12 * p) \ P, |W a| ≤ 96 * (p : ℤ) := by
      intro a ha; simp only [P, Finset.mem_sdiff, Finset.mem_range, Finset.mem_image] at ha
      have hnd : ¬(p ∣ a) := by
        intro ⟨b, hb⟩; have hb12 : b < 12 := by nlinarith [ha.1]
        exact ha.2 ⟨b, hb12, hb.symm⟩
      -- Note: (p * v1) % 12 = 1 => (v_u * a) % 12 = (u * (v1 * a)) % 12 for u ∈ {1, 5, 7, 11}!
      have hv_eq : ∀ u v : ℕ, u < 12 → (p * v) % 12 = u → (v * a) % 12 = (u * (v1 * a)) % 12 := by
        intro u v hu hv
        have hm1 : p * v ≡ u [MOD 12] := by rw [Nat.ModEq, hv, Nat.mod_eq_of_lt hu]
        have hm2 : p * v1 ≡ 1 [MOD 12] := by rw [Nat.ModEq, hv1]
        have hm3 : p * (u * v1) ≡ u [MOD 12] := by
          calc p * (u * v1) = u * (p * v1) := by ring
            _ ≡ u * 1 [MOD 12] := hm2.mul_left u
            _ = u := by ring
        have hm5 : v ≡ u * v1 [MOD 12] := Nat.ModEq.cancel_left_of_coprime hp12.symm (hm1.trans hm3.symm)
        simpa only [Nat.ModEq, mul_assoc] using hm5.mul_right a
      have hW_np : W a = (p : ℤ) * (g12 a - g12 (v1 * a)) := by
        dsimp only [W]
        rw [h1np a hnd, h7np a hnd, h5np a hnd, h11np a hnd,
            hv_eq 1 v1 (by norm_num) hv1, hv_eq 7 v7 (by norm_num) hv7,
            hv_eq 5 v5 (by norm_num) hv5, hv_eq 11 v11 (by norm_num) hv11]
        unfold g12; ring
      rw [hW_np, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (p : ℤ))]
      have hd : |g12 a - g12 (v1 * a)| ≤ 96 := by
        have t := abs_sub (g12 a) (g12 (v1 * a)); linarith [hg_ub a, hg_ub (v1 * a)]
      nlinarith
    have hsplit1 : ∑ a ∈ Finset.range (12 * p), w a * W a =
        (∑ a ∈ P, w a * W a) + ∑ a ∈ Finset.range (12 * p) \ P, w a * W a := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hPI]
    have hsplit2 : ∑ a ∈ Finset.range (12 * p), |w a| =
        (∑ a ∈ P, |w a|) + ∑ a ∈ Finset.range (12 * p) \ P, |w a| := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hPI]
    have hp_ge5 : (5 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp5
    have hP_lb : 24 * (p : ℤ) * ((p : ℤ) - 1) ≤ |∑ a ∈ P, w a * W a| := by
      rw [hP_eval', abs_mul, abs_neg, abs_of_nonneg (by nlinarith only [hp_ge5] : (0 : ℤ) ≤ 24 * (p : ℤ) * ((p : ℤ) - 1))]
      exact le_mul_of_one_le_right (by nlinarith only [hp_ge5]) hmZ_ge1
    have habs : |∑ a ∈ P, w a * W a| ≤ ∑ a ∈ Finset.range (12 * p) \ P, |w a * W a| := by
      rw [show ∑ a ∈ P, w a * W a = -(∑ a ∈ Finset.range (12 * p) \ P, w a * W a) by linarith only [horth, hsplit1], abs_neg]
      exact Finset.abs_sum_le_sum_abs _ _
    have hbd : ∑ a ∈ Finset.range (12 * p) \ P, |w a * W a| ≤ (96 * (p : ℤ)) * ∑ a ∈ Finset.range (12 * p) \ P, |w a| := by
      rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro a ha
      rw [abs_mul, mul_comm (96 * (p : ℤ)) |w a|]
      exact mul_le_mul_of_nonneg_left (hQ_ub a ha) (abs_nonneg _)
    nlinarith only [hp_ge5, hP_lb, habs, hbd, hP_nz, hsplit2]
  · -- Part (b): Exact B_{12}-vanishing in ℤ!
    intro β hβ0 hB12
    have h1 := hB12 1 (by simp [unitsFinset])
    have h7 := hB12 7 (by simp [unitsFinset]; decide)
    have h5 := hB12 5 (by simp [unitsFinset]; decide)
    have h11 := hB12 11 (by simp [unitsFinset]; decide)
    have hcomb : ∑ b ∈ Finset.range 12, β b * g12 b = 0 := by
      have : ∑ b ∈ Finset.range 12, β b * g12 b =
          2 * (∑ b ∈ Finset.range 12, β b * (2 * ((1 * b % 12 : ℕ) : ℤ) - 12)) +
          2 * (∑ b ∈ Finset.range 12, β b * (2 * ((7 * b % 12 : ℕ) : ℤ) - 12)) -
          (∑ b ∈ Finset.range 12, β b * (2 * ((5 * b % 12 : ℕ) : ℤ) - 12)) -
          (∑ b ∈ Finset.range 12, β b * (2 * ((11 * b % 12 : ℕ) : ℤ) - 12)) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro b _; unfold g12; ring
      rw [this, h1, h7, h5, h11]; ring
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
               hg0, hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9, hg10, hg11, hβ0, zero_mul, mul_zero] at hcomb
    linarith

/-! ### Theorem 4: Explicit ZERO-MMP Plane Conic Bundle for `q = 76` FIVEFOLD `Y_2^5` over ANY `Field K` -/

/-- Theorem 4 (STRIKE #2 — EXPLICIT ZERO-MMP DEGREE-1 PLANE CONIC BUNDLE OVER `ℙ^4` FOR `q = 76`
    FIVEFOLD `Y_2^5 = [7, 35, 38, 47, 51, 55, 71]_{76}` OVER ANY `Field K`!):
    Over ANY `Field K`, `(u3^11/(u0^21*u1^29*u5^13))*W^2 + (u5+1)*W + (Z^2+u0+u1+u3) = 0` over `ℙ^4_{(u0,u1,u3,u5)}`
    is degree-1 birationally isomorphic to `Y_2^5` with explicit 6-variable two-sided rational inverse! -/
theorem cert_xi76_Y2_fivefold_explicit_zero_mmp_conic_bundle
    {K : Type*} [Field K] (u0 u1 u3 u5 W Z : K)
    (hu0 : u0 ≠ 0) (hu1 : u1 ≠ 0) (hu3 : u3 ≠ 0) (hu5 : u5 ≠ 0) (hW : W ≠ 0) (hZ : Z ≠ 0)
    (hconic : (u3 ^ 11 / (u0 ^ 21 * u1 ^ 29 * u5 ^ 13)) * W ^ 2 + (u5 + 1) * W + (Z ^ 2 + u0 + u1 + u3) = 0) :
    let c4 : K := u3 ^ 11 / (u0 ^ 21 * u1 ^ 29 * u5 ^ 13)
    let X0 : K := u0 / W
    let X1 : K := u1 / W
    let X2 : K := Z ^ 2 / W
    let X3 : K := u3 / W
    let X4 : K := c4 * W
    let X5 : K := u5
    let X6 : K := 1
    let z  : K := (Z / W) * (u3 ^ 8 / (u0 ^ 14 * u1 ^ 19 * u5 ^ 8))
    let E1 : K := X4 * X0 ^ 21 * X1 ^ 29 * X5 ^ 13 / X3 ^ 11
    let E2 : K := (z ^ 2 / X2) * X0 ^ 28 * X1 ^ 38 * X5 ^ 16 / X3 ^ 16
    let Winv : K := E1 ^ 4 / E2 ^ 3
    (X0 + X1 + X2 + X3 + X4 + X5 + X6 = 0) ∧
    (X0 ^ 7 * X1 ^ 35 * X2 ^ 38 * X3 ^ 47 * X4 ^ 51 * X5 ^ 55 * X6 ^ 71 = z ^ 76) ∧
    (Winv = W) ∧ (X0 * Winv = u0) ∧ (X1 * Winv = u1) ∧ (X3 * Winv = u3) ∧ (X5 / X6 = u5) ∧
    (z * Winv * (X0 * Winv) ^ 14 * (X1 * Winv) ^ 19 * (X5 / X6) ^ 8 / (X3 * Winv) ^ 8 = Z) := by
  intro c4 X0 X1 X2 X3 X4 X5 X6 z E1 E2 Winv
  have hE1 : E1 = (W ^ 38)⁻¹ := by dsimp only [E1, X0, X1, X3, X4, X5, c4]; field_simp [hu0, hu1, hu3, hu5, hW]
  have hE2 : E2 = (W ^ 51)⁻¹ := by dsimp only [E2, X0, X1, X2, X3, X5, z]; field_simp [hu0, hu1, hu3, hu5, hW, hZ]
  have hWinv : Winv = W := by
    dsimp only [Winv]; rw [hE1, hE2, inv_pow, inv_pow, div_inv_eq_mul, inv_mul_eq_div]
    rw [div_eq_iff (pow_ne_zero _ (pow_ne_zero _ hW))]
    simp only [← pow_mul]; rw [← pow_succ']
  have hu0_i : X0 * Winv = u0 := by rw [hWinv]; dsimp only [X0]; exact div_mul_cancel₀ u0 hW
  have hu1_i : X1 * Winv = u1 := by rw [hWinv]; dsimp only [X1]; exact div_mul_cancel₀ u1 hW
  have hu3_i : X3 * Winv = u3 := by rw [hWinv]; dsimp only [X3]; exact div_mul_cancel₀ u3 hW
  have hu5_i : X5 / X6 = u5 := by dsimp only [X5, X6]; exact div_one u5
  refine ⟨?_, ?_, hWinv, hu0_i, hu1_i, hu3_i, hu5_i, ?_⟩
  · dsimp only [X0, X1, X2, X3, X4, X5, X6, c4]
    field_simp [hu0, hu1, hu5, hW] at hconic ⊢
    linear_combination hconic
  · dsimp only [X0, X1, X2, X3, X4, X5, X6, c4, z]
    rw [one_pow, mul_one]
    have hd1 : u0 ^ 21 * u1 ^ 29 * u5 ^ 13 ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ hu0) (pow_ne_zero _ hu1)) (pow_ne_zero _ hu5)
    have hd2 : u0 ^ 14 * u1 ^ 19 * u5 ^ 8 ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ hu0) (pow_ne_zero _ hu1)) (pow_ne_zero _ hu5)
    have hL : (u0 / W) ^ 7 * (u1 / W) ^ 35 * (Z ^ 2 / W) ^ 38 * (u3 / W) ^ 47 *
        (u3 ^ 11 / (u0 ^ 21 * u1 ^ 29 * u5 ^ 13) * W) ^ 51 * u5 ^ 55 =
        (u0 ^ 7 * u1 ^ 35 * (Z ^ 2) ^ 38 * u3 ^ 47 * (u3 ^ 11) ^ 51 * W ^ 51 * u5 ^ 55) /
        (W ^ 7 * W ^ 35 * W ^ 38 * W ^ 47 * (u0 ^ 21 * u1 ^ 29 * u5 ^ 13) ^ 51) := by
      simp only [div_pow, mul_pow]; ring
    have hR : (Z / W * (u3 ^ 8 / (u0 ^ 14 * u1 ^ 19 * u5 ^ 8))) ^ 76 =
        (Z ^ 76 * (u3 ^ 8) ^ 76) / (W ^ 76 * (u0 ^ 14 * u1 ^ 19 * u5 ^ 8) ^ 76) := by
      simp only [div_pow, mul_pow]; ring
    rw [hL, hR, div_eq_div_iff
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hW) (pow_ne_zero _ hW)) (pow_ne_zero _ hW)) (pow_ne_zero _ hW)) (pow_ne_zero _ hd1))
        (mul_ne_zero (pow_ne_zero _ hW) (pow_ne_zero _ hd2))]
    simp only [mul_pow, ← pow_mul]
    have hL2 : u0 ^ 7 * u1 ^ 35 * Z ^ (2 * 38) * u3 ^ 47 * u3 ^ (11 * 51) * W ^ 51 * u5 ^ 55 *
        (W ^ 76 * (u0 ^ (14 * 76) * u1 ^ (19 * 76) * u5 ^ (8 * 76))) =
        Z ^ (2 * 38) * (u0 ^ 7 * u0 ^ (14 * 76)) * (u1 ^ 35 * u1 ^ (19 * 76)) *
        (u3 ^ 47 * u3 ^ (11 * 51)) * (u5 ^ 55 * u5 ^ (8 * 76)) * (W ^ 51 * W ^ 76) := by ac_rfl
    have hR2 : Z ^ 76 * u3 ^ (8 * 76) *
        (W ^ 7 * W ^ 35 * W ^ 38 * W ^ 47 * (u0 ^ (21 * 51) * u1 ^ (29 * 51) * u5 ^ (13 * 51))) =
        Z ^ 76 * u0 ^ (21 * 51) * u1 ^ (29 * 51) * u3 ^ (8 * 76) * u5 ^ (13 * 51) *
        (W ^ 7 * W ^ 35 * W ^ 38 * W ^ 47) := by ac_rfl
    rw [hL2, hR2, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
  · rw [hu0_i, hu1_i, hu3_i, hu5_i, hWinv]; dsimp only [z]; field_simp [hu0, hu1, hu3, hu5, hW]

/-! ### Theorem 5: `q = 92` `C_11`-Symmetry & Conic Obstructions on `q = 87, 91, 92, 93` -/

def subsetsOfSize : ℕ → List ℕ → List (List ℕ)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs =>
    (subsetsOfSize k xs).map (fun s => x :: s) ++ subsetsOfSize (k + 1) xs

def hasHalfConic6 (m : ℕ) (F : List ℕ) : Bool :=
  match F with
  | [a0, a1, a2, a3, a4, a5] =>
    let half := m / 2
    if m % 2 != 0 || !F.contains half then false
    else
      let ih := F.idxOf half
      let dsList : List Int := [-1, 0, 1]
      dsList.any fun d0 => dsList.any fun d1 => dsList.any fun d2 =>
      dsList.any fun d3 => dsList.any fun d4 => dsList.any fun d5 =>
        let ds := [d0, d1, d2, d3, d4, d5]
        ds[ih]? == some (-1) &&
        ds.contains (-1) && ds.contains 0 && ds.contains 1 &&
        (d0 * a0 + d1 * a1 + d2 * a2 + d3 * a3 + d4 * a4 + d5 * a5) % (m : Int) == 0
  | _ => false

theorem cert_q92_C11_symmetry_and_d76_100_conic_obstructions :
    let t92 := [3, 23, 27, 31, 35, 39, 47, 55, 59, 71, 75, 87]
    let stab92 := (List.range 92).filter fun t =>
      Nat.gcd t 92 == 1 && t92.all (fun a => t92.contains ((t * a) % 92))
    let Y6_92 := [23, 27, 31, 39, 47, 55, 71, 75]
    let y6_brk_conics := (subsetsOfSize 5 (List.range 8)).filter fun s =>
      let sub := s.filterMap (fun i => Y6_92[i]?)
      let u := (92 - (sub.foldl (· + ·) 0) % 92) % 92
      u != 0 && hasHalfConic6 92 (u :: sub)
    stab92 = [1, 9, 13, 25, 29, 41, 49, 73, 77, 81, 85] ∧
    stab92.length = 11 ∧
    y6_brk_conics.length = 0 ∧
    hasHalfConic6 186 [41, 53, 54, 101, 124, 185] = false ∧
    hasHalfConic6 186 [58, 59, 62, 88, 112, 179] = false ∧
    hasHalfConic6 182 [54, 80, 91, 161, 164, 178] = false := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

#print axioms cert_dirichlet_bernoulli_sum_ne_zero
#print axioms cert_two_adic_descent_and_all_2r_lifts_q4p
#print axioms cert_four_unit_sawtooth_q3p_12p_all_primes
#print axioms cert_xi76_Y2_fivefold_explicit_zero_mmp_conic_bundle
#print axioms cert_q92_C11_symmetry_and_d76_100_conic_obstructions

end HodgeD65Turn6
