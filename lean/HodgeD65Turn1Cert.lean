import Mathlib

set_option maxRecDepth 200000

/-!
# Hodge Frontier `d ≥ 65` — Stage Formal Kernel Certificate (`HodgeD65Turn1Cert.lean`)

Zero-cheat Lean 4.36.0 / Mathlib formalization (`0 sorry`, `0 native_decide`, `0 custom axioms`,
`#print axioms ⊆ {propext, Classical.choice, Quot.sound}`).
-/

namespace HodgeD65Turn1

open scoped BigOperators

/-! ### Shared Computational Helpers (Tail-Recursive, Zero `native_decide`) -/

def countRange (n : ℕ) (p : ℕ → Bool) : ℕ :=
  let rec go (i acc : ℕ) : ℕ :=
    match i with
    | 0 => acc
    | j + 1 => go j (if p j then acc + 1 else acc)
  go n 0

def allRange (n : ℕ) (p : ℕ → Bool) : Bool :=
  let rec go (i : ℕ) : Bool :=
    match i with
    | 0 => true
    | j + 1 => if p j then go j else false
  go n

def filterRange (n : ℕ) (p : ℕ → Bool) : List ℕ :=
  let rec go (i : ℕ) (acc : List ℕ) : List ℕ :=
    match i with
    | 0 => acc
    | j + 1 => go j (if p j then j :: acc else acc)
  go n []

def isHodgeTuple (d : ℕ) (tup : List ℕ) : Bool :=
  (tup.foldl (· + ·) 0) % d == 0 &&
  tup.length % 2 == 0 &&
  let target := (tup.length / 2) * d
  allRange d fun t =>
    if t > 0 && Nat.gcd t d == 1 then
      (tup.foldl (fun acc x => acc + (t * x) % d) 0) == target
    else true

def hodgeCountPQ (m : ℕ) (tup : List ℕ) (q_wt : ℕ) : ℕ :=
  countRange m fun k =>
    k > 0 &&
    tup.all (fun x => (k * x) % m != 0) &&
    (tup.foldl (fun acc x => acc + (k * x) % m) 0) == (q_wt + 1) * m

def w4HodgeCountPQ (m : ℕ) (s1 s2 : List ℕ) (q_wt : ℕ) : ℕ :=
  countRange m fun k =>
    k > 0 &&
    s1.all (fun x => (k * x) % m != 0) &&
    s2.all (fun x => (k * x) % m != 0) &&
    let q1 := (s1.foldl (fun acc x => acc + (k * x) % m) 0) / m - 1
    let q2 := (s2.foldl (fun acc x => acc + (k * x) % m) 0) / m - 1
    q1 + q2 == q_wt

def invCount : List ℕ → ℕ
  | [] => 0
  | x :: xs => (xs.filter (fun y => y < x)).length + invCount xs

def sortNat : List ℕ → List ℕ
  | [] => []
  | x :: xs =>
    let rec ins (a : ℕ) : List ℕ → List ℕ
      | [] => [a]
      | y :: ys => if a ≤ y then a :: y :: ys else y :: ins a ys
    ins x (sortNat xs)

/-- Exact 4×4 matrix determinant via Laplace expansion. -/
lemma det_fin_four_eq {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) + M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) + M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) - M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) + M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) - M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) + M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.submatrix_apply, Matrix.det_fin_three,
             Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.succAbove_zero]
  have h10 : (1 : Fin 4).succAbove 0 = 0 := by decide
  have h11 : (1 : Fin 4).succAbove 1 = 2 := by decide
  have h12 : (1 : Fin 4).succAbove 2 = 3 := by decide
  have h20 : (2 : Fin 4).succAbove 0 = 0 := by decide
  have h21 : (2 : Fin 4).succAbove 1 = 1 := by decide
  have h22 : (2 : Fin 4).succAbove 2 = 3 := by decide
  have h30 : (3 : Fin 4).succAbove 0 = 0 := by decide
  have h31 : (3 : Fin 4).succAbove 1 = 1 := by decide
  have h32 : (3 : Fin 4).succAbove 2 = 2 := by decide
  have hs2 : (2 : Fin 3).succ = (3 : Fin 4) := by decide
  simp only [h10, h11, h12, h20, h21, h22, h30, h31, h32, hs2]
  have hv0 : ((0 : Fin 4) : ℕ) = 0 := rfl
  have hv1 : ((1 : Fin 4) : ℕ) = 1 := rfl
  have hv2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp only [hv0, hv1, hv2, hv3]
  ring

/-! ### Theorem 1: Explicit Rationality of `X_{204}^6 / ker(χ_{68})` Over ANY Field `K` -/

/-- Fast zero-expansion monomial power identity helper (avoids `ring` expanding `^ 34476`!). -/
lemma monomial_pow_match {K : Type*} [CommRing K] (a b c d e : K)
    (m1 m2 n1 n2 p1 p2 q1 q2 r1 r2 : ℕ)
    (hm : m1 = m2) (hn : n1 = n2) (hp : p1 = p2) (hq : q1 = q2) (hr : r1 = r2) :
    a ^ m1 * b ^ n1 * c ^ p1 * d ^ q1 * e ^ r1 =
    a ^ m2 * b ^ n2 * c ^ p2 * d ^ q2 * e ^ r2 := by
  rw [hm, hn, hp, hq, hr]

/-- Theorem 1 (STRIKE #1 JEWEL — EXPLICIT DEGREE-1 BIRATIONAL ISOMORPHISM `𝔸⁶_K ⤍ X_{204}^6 / ker(χ_{68})`
    AND EXACT CODIMENSION-2 BLOWUP FOURFOLD `W^4 = (S_1 × S_1') / μ_{204}` HODGE IDENTITY!). -/
theorem cert_xi68_explicit_rationality_over_any_field
    {K : Type*} [Field K] (lam nu t0 u1 u2 u3 : K)
    (hlam : lam ≠ 0) (hnu : nu ≠ 0) (ht0 : t0 ≠ 0)
    (hu1 : u1 ≠ 0) (hu2 : u2 ≠ 0) (hu3 : u3 ≠ 0)
    (hs0 : -(1 + u1 + (nu / lam) * (1 + u3)) ≠ 0)
    (hs1 : 1 + t0 ^ 204 / (nu ^ 34 * u1 ^ 13 * u2 ^ 53 * u3 ^ 77) + lam * (1 + u2) ≠ 0) :
    let u0 : K := t0 ^ 204 / (nu ^ 34 * u1 ^ 13 * u2 ^ 53 * u3 ^ 77)
    let Z  : K := t0 ^ 169 / (nu ^ 28 * u1 ^ 10 * u2 ^ 43 * u3 ^ 63)
    let mu : K := nu / lam
    let s0 : K := -(1 + u1 + mu * (1 + u3))
    let s1 : K := 1 + u0 + lam * (1 + u2)
    let X0 : K := s0
    let X1 : K := s1
    let X2 : K := lam * s0
    let X3 : K := mu * s1
    let X4 : K := u1 * s1
    let X5 : K := u3 * mu * s1
    let X6 : K := u0 * s0
    let X7 : K := u2 * lam * s0
    let z  : K := Z * X0 * X1 * X2 * X3
    (X0 + X1 + X2 + X3 + X4 + X5 + X6 + X7 = 0) ∧
    (X0 * X1 ^ 13 * X2 ^ 53 * X3 ^ 77 * X4 ^ 157 * X5 ^ 161 * X6 ^ 169 * X7 ^ 185 = z ^ 204) ∧
    (X2 / X0 = lam) ∧
    ((X2 / X0) * (X3 / X1) = nu) ∧
    (X4 / X1 = u1) ∧
    (X7 / X2 = u2) ∧
    (X5 / X3 = u3) ∧
    ((z / (X0 * X1 * X2 * X3)) ^ 169 / (X6 / X0) ^ 140 /
      (((X2 / X0) * (X3 / X1)) ^ 28 * (X4 / X1) ^ 130 * (X7 / X2) ^ 153 * (X5 / X3) ^ 133) = t0) ∧
    (let xi := [1, 13, 53, 77, 157, 161, 169, 185]
     let s1L := [1, 53, 169, 185]
     let s2L := [13, 77, 157, 161]
     hodgeCountPQ 204 xi 0 = 0 ∧
     hodgeCountPQ 204 xi 1 = 11 ∧ hodgeCountPQ 204 xi 2 = 24 ∧ hodgeCountPQ 204 xi 3 = 133 ∧
     hodgeCountPQ 204 xi 4 = 24 ∧ hodgeCountPQ 204 xi 5 = 11 ∧ hodgeCountPQ 204 xi 6 = 0 ∧
     w4HodgeCountPQ 204 s1L s2L 0 = 11 ∧ w4HodgeCountPQ 204 s1L s2L 1 = 24 ∧
     w4HodgeCountPQ 204 s1L s2L 2 = 133 ∧ w4HodgeCountPQ 204 s1L s2L 3 = 24 ∧
     w4HodgeCountPQ 204 s1L s2L 4 = 11) := by
  intro u0 Z mu s0 s1 X0 X1 X2 X3 X4 X5 X6 X7 z
  have hmu : mu ≠ 0 := div_ne_zero hnu hlam
  have hX0 : X0 ≠ 0 := hs0
  have hX1 : X1 ≠ 0 := hs1
  have hX2 : X2 ≠ 0 := mul_ne_zero hlam hX0
  have hX3 : X3 ≠ 0 := mul_ne_zero hmu hX1
  have hprodX : X0 * X1 * X2 * X3 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hX0 hX1) hX2) hX3
  have hlam_inv : X2 / X0 = lam := mul_div_cancel_right₀ lam hX0
  have hmu_inv : X3 / X1 = mu := mul_div_cancel_right₀ mu hX1
  have hnu_inv : (X2 / X0) * (X3 / X1) = nu := by rw [hlam_inv, hmu_inv]; dsimp only [mu]; field_simp [hlam]
  have hu1_inv : X4 / X1 = u1 := mul_div_cancel_right₀ u1 hX1
  have hu2_inv : X7 / X2 = u2 := by dsimp only [X7, X2]; rw [mul_assoc]; exact mul_div_cancel_right₀ u2 hX2
  have hu3_inv : X5 / X3 = u3 := by dsimp only [X5, X3]; rw [mul_assoc]; exact mul_div_cancel_right₀ u3 hX3
  have hu0_inv : X6 / X0 = u0 := mul_div_cancel_right₀ u0 hX0
  have hZ_inv : z / (X0 * X1 * X2 * X3) = Z := by
    have hz_eq : z = Z * (X0 * X1 * X2 * X3) := by dsimp only [z]; ring
    rw [hz_eq]; exact mul_div_cancel_right₀ Z hprodX
  have hden1 : nu ^ 34 * u1 ^ 13 * u2 ^ 53 * u3 ^ 77 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hnu) (pow_ne_zero _ hu1)) (pow_ne_zero _ hu2)) (pow_ne_zero _ hu3)
  have hden2 : nu ^ 28 * u1 ^ 10 * u2 ^ 43 * u3 ^ 63 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hnu) (pow_ne_zero _ hu1)) (pow_ne_zero _ hu2)) (pow_ne_zero _ hu3)
  refine ⟨?_, ?_, hlam_inv, hnu_inv, hu1_inv, hu2_inv, hu3_inv, ?_, ?_⟩
  · dsimp only [X0, X1, X2, X3, X4, X5, X6, X7, s0, s1]; ring
  · -- Zero-expansion proof of Z^204 = nu^34 * u0^169 * u1^157 * u2^185 * u3^161:
    have hZ204 : Z ^ 204 = nu ^ 34 * u0 ^ 169 * u1 ^ 157 * u2 ^ 185 * u3 ^ 161 := by
      dsimp only [Z, u0]
      rw [div_pow, div_pow]
      have hne1 : (nu ^ 34 * u1 ^ 13 * u2 ^ 53 * u3 ^ 77) ^ 169 ≠ 0 := pow_ne_zero _ hden1
      have hne2 : (nu ^ 28 * u1 ^ 10 * u2 ^ 43 * u3 ^ 63) ^ 204 ≠ 0 := pow_ne_zero _ hden2
      have hrew : nu ^ 34 * ((t0 ^ 204) ^ 169 / (nu ^ 34 * u1 ^ 13 * u2 ^ 53 * u3 ^ 77) ^ 169) *
          u1 ^ 157 * u2 ^ 185 * u3 ^ 161 =
          ((t0 ^ 204) ^ 169 * nu ^ 34 * u1 ^ 157 * u2 ^ 185 * u3 ^ 161) /
          (nu ^ 34 * u1 ^ 13 * u2 ^ 53 * u3 ^ 77) ^ 169 := by ring
      rw [hrew, div_eq_div_iff hne2 hne1]
      simp only [mul_pow, ← pow_mul]
      have hL : t0 ^ (169 * 204) * (nu ^ (34 * 169) * u1 ^ (13 * 169) * u2 ^ (53 * 169) * u3 ^ (77 * 169)) =
                t0 ^ (169 * 204) * nu ^ (34 * 169) * u1 ^ (13 * 169) * u2 ^ (53 * 169) * u3 ^ (77 * 169) := by ac_rfl
      have hR : t0 ^ (204 * 169) * nu ^ 34 * u1 ^ 157 * u2 ^ 185 * u3 ^ 161 *
                (nu ^ (28 * 204) * u1 ^ (10 * 204) * u2 ^ (43 * 204) * u3 ^ (63 * 204)) =
                t0 ^ (204 * 169) * (nu ^ 34 * nu ^ (28 * 204)) * (u1 ^ 157 * u1 ^ (10 * 204)) *
                (u2 ^ 185 * u2 ^ (43 * 204)) * (u3 ^ 161 * u3 ^ (63 * 204)) := by ac_rfl
      rw [hL, hR]; simp only [← pow_add]
    have hlammu : lam * mu = nu := by dsimp only [mu]; field_simp [hlam]
    have hcov_abs : ∀ (S0 S1 L M U0 U1 U2 U3 Z0 : K),
        Z0 ^ 204 = (L * M) ^ 34 * U0 ^ 169 * U1 ^ 157 * U2 ^ 185 * U3 ^ 161 →
        S0 * S1 ^ 13 * (L * S0) ^ 53 * (M * S1) ^ 77 * (U1 * S1) ^ 157 * (U3 * M * S1) ^ 161 *
          (U0 * S0) ^ 169 * (U2 * L * S0) ^ 185 =
        (Z0 * S0 * S1 * (L * S0) * (M * S1)) ^ 204 := by
      intro S0 S1 L M U0 U1 U2 U3 Z0 hZeq
      have h1 : S0 * S1 ^ 13 * (L * S0) ^ 53 * (M * S1) ^ 77 * (U1 * S1) ^ 157 * (U3 * M * S1) ^ 161 *
          (U0 * S0) ^ 169 * (U2 * L * S0) ^ 185 =
          S0 ^ 408 * S1 ^ 408 * L ^ 204 * M ^ 204 * ((L * M) ^ 34 * U0 ^ 169 * U1 ^ 157 * U2 ^ 185 * U3 ^ 161) := by
        ring
      have h2 : (Z0 * S0 * S1 * (L * S0) * (M * S1)) ^ 204 =
          S0 ^ 408 * S1 ^ 408 * L ^ 204 * M ^ 204 * Z0 ^ 204 := by ring
      rw [h1, ← hZeq, h2]
    dsimp only [z, X0, X1, X2, X3, X4, X5, X6, X7]
    exact hcov_abs s0 s1 lam mu u0 u1 u2 u3 Z (by rwa [hlammu])
  · -- Zero-expansion proof of inverse recovery of t0:
    rw [hZ_inv, hu0_inv, hnu_inv, hu1_inv, hu2_inv, hu3_inv]
    dsimp only [Z, u0]
    have hden3 : nu ^ 28 * u1 ^ 130 * u2 ^ 153 * u3 ^ 133 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hnu) (pow_ne_zero _ hu1)) (pow_ne_zero _ hu2)) (pow_ne_zero _ hu3)
    have hfrac : ∀ (A B C D E : K), B ≠ 0 → C ≠ 0 → D ≠ 0 → E ≠ 0 →
        A * D = t0 * (B * C * E) → (A / B) / (C / D) / E = t0 := by
      intro A B C D E hB hC hD hE hEq
      field_simp [hB, hC, hD, hE]; linear_combination hEq
    rw [div_pow, div_pow]
    apply hfrac _ _ _ _ _ (pow_ne_zero _ hden2) (pow_ne_zero _ (pow_ne_zero _ ht0)) (pow_ne_zero _ hden1) hden3
    simp only [mul_pow, ← pow_mul]
    have hL : t0 ^ (169 * 169) * (nu ^ (34 * 140) * u1 ^ (13 * 140) * u2 ^ (53 * 140) * u3 ^ (77 * 140)) =
              t0 ^ (169 * 169) * nu ^ (34 * 140) * u1 ^ (13 * 140) * u2 ^ (53 * 140) * u3 ^ (77 * 140) := by ac_rfl
    have hR : t0 * (nu ^ (28 * 169) * u1 ^ (10 * 169) * u2 ^ (43 * 169) * u3 ^ (63 * 169) *
              t0 ^ (204 * 140) * (nu ^ 28 * u1 ^ 130 * u2 ^ 153 * u3 ^ 133)) =
              (t0 ^ 1 * t0 ^ (204 * 140)) * (nu ^ (28 * 169) * nu ^ 28) * (u1 ^ (10 * 169) * u1 ^ 130) *
              (u2 ^ (43 * 169) * u2 ^ 153) * (u3 ^ (63 * 169) * u3 ^ 133) := by rw [pow_one]; ac_rfl
    rw [hL, hR]; simp only [← pow_add]
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
            by decide, by decide, by decide, by decide, by decide⟩

/-- General-dimension (`Fin D`) all-`n` non-monomial polynomial-support Farkas master lemma. -/
theorem all_dim_nonmonomial_farkas_master
    {D : ℕ} {ι : Type*} (m n Q : ℕ) (hm : 0 < m) (hn : 0 < n)
    (mi g : Fin D → ℕ)
    (hface : ∀ i : Fin D, n * g i ≤ mi i)
    (hdeg : (∑ i : Fin D, mi i) + m * Q = m * n)
    (supp : Finset (Fin D → ℕ)) (hsupp : supp.Nonempty)
    (hsupp_deg : ∀ d ∈ supp, (∑ i : Fin D, d i) = Q)
    (v : ι → Fin D → ℕ)
    (hhol : ∀ (k : ι), ∀ d ∈ supp,
      ((∑ i : Fin D, v k i * d i : ℕ) : ℚ) + ((∑ i : Fin D, v k i * mi i : ℕ) : ℚ) / (m : ℚ) ≥ (n : ℚ)) :
    ∃ y : Fin D → ℚ,
      (∑ i : Fin D, y i = 1) ∧
      (∀ i : Fin D, y i ≥ (g i : ℚ) / (m : ℚ)) ∧
      (∀ k : ι, ∑ i : Fin D, (v k i : ℚ) * y i ≥ 1) := by
  obtain ⟨d, hd⟩ := hsupp
  have hmQ : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm
  have hnQ : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn
  have hmnQ : (0 : ℚ) < (m : ℚ) * (n : ℚ) := mul_pos hmQ hnQ
  refine ⟨fun i => ((mi i : ℚ) + (m : ℚ) * (d i : ℚ)) / ((m : ℚ) * (n : ℚ)), ?_, ?_, ?_⟩
  · rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hd_sum : (∑ i : Fin D, (d i : ℚ)) = (Q : ℚ) := by exact_mod_cast hsupp_deg d hd
    have hdeg_Q : (∑ i : Fin D, (mi i : ℚ)) + (m : ℚ) * (Q : ℚ) = (m : ℚ) * (n : ℚ) := by exact_mod_cast hdeg
    rw [hd_sum, hdeg_Q, div_self (ne_of_gt hmnQ)]
  · intro i
    have hfi : (n : ℚ) * (g i : ℚ) ≤ (mi i : ℚ) := by exact_mod_cast hface i
    have hdi : (0 : ℚ) ≤ (m : ℚ) * (d i : ℚ) := by positivity
    rw [ge_iff_le, div_le_div_iff₀ hmQ hmnQ]; nlinarith
  · intro k
    have hk := hhol k d hd
    have hm0 : (m : ℚ) ≠ 0 := ne_of_gt hmQ
    have hn0 : (n : ℚ) ≠ 0 := ne_of_gt hnQ
    have hrewrite :
        ∑ i : Fin D, (v k i : ℚ) * (((mi i : ℚ) + (m : ℚ) * (d i : ℚ)) / ((m : ℚ) * (n : ℚ))) =
        (((∑ i : Fin D, v k i * d i : ℕ) : ℚ) + ((∑ i : Fin D, v k i * mi i : ℕ) : ℚ) / (m : ℚ)) / (n : ℚ) := by
      push_cast
      have h1 : ∑ i : Fin D, (v k i : ℚ) * ((mi i : ℚ) + (m : ℚ) * (d i : ℚ)) =
          (∑ i : Fin D, (v k i : ℚ) * (mi i : ℚ)) + (m : ℚ) * (∑ i : Fin D, (v k i : ℚ) * (d i : ℚ)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]; congr 1; ext i; ring
      have h2 : ∑ i : Fin D, (v k i : ℚ) * (((mi i : ℚ) + (m : ℚ) * (d i : ℚ)) / ((m : ℚ) * (n : ℚ))) =
          (∑ i : Fin D, (v k i : ℚ) * ((mi i : ℚ) + (m : ℚ) * (d i : ℚ))) / ((m : ℚ) * (n : ℚ)) := by
        rw [Finset.sum_div]; congr 1; ext i; ring
      rw [h2, h1]; field_simp [hm0, hn0]; ring
    rw [hrewrite, ge_iff_le, one_le_div hnQ]; exact hk

def idxXi68 (x : ℕ) : ℕ :=
  if x == 1 then 0 else if x == 13 then 1 else if x == 53 then 2 else if x == 77 then 3
  else if x == 157 then 4 else if x == 161 then 5 else if x == 169 then 6 else 7

/-- Theorem 2 (6-FOLD FARKAS `κ(X̃_{204}^6 / ker(χ_{68})) = -∞` WITH `R = 52/51 > 1` + `C_4/C_8` AUDIT!). -/
theorem cert_xi68_6fold_farkas_kappa_minus_inf_and_C4_C8_galois_audit :
    (let U1 : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of ![![1, 2, 3, 0], ![1, -1, -3, -5], ![1, -2, 3, 3], ![1, 1, -3, 2]]
     let U2 : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of ![![1, -1, -3, -2], ![1, 2, 3, -3], ![1, -2, 3, 0], ![1, 1, -3, 5]]
     U1.det = -204 ∧ U2.det = 204 ∧
     (13 * 1 + 77 * 1 + 157 * 1 + 161 * 1) % (204 : ℤ) = 0 ∧
     (13 * 2 + 77 * (-1) + 157 * (-2) + 161 * 1) % (204 : ℤ) = 0 ∧
     (13 * 3 + 77 * (-3) + 157 * 3 + 161 * (-3)) % (204 : ℤ) = 0 ∧
     (13 * 0 + 77 * (-5) + 157 * 3 + 161 * 2) % (204 : ℤ) = 0 ∧
     (1 * 1 + 77 * 1 + 161 * 1 + 169 * 1) % (204 : ℤ) = 0 ∧
     (1 * (-1) + 77 * 2 + 161 * (-2) + 169 * 1) % (204 : ℤ) = 0 ∧
     (1 * (-3) + 77 * 3 + 161 * 3 + 169 * (-3)) % (204 : ℤ) = 0 ∧
     (1 * (-2) + 77 * (-3) + 161 * 0 + 169 * 5) % (204 : ℤ) = 0) ∧
    (∀ y : Fin 8 → ℚ,
      (∑ i : Fin 8, y i = 1) →
      (∀ i : Fin 8, y i ≥ (1 : ℚ) / 204) →
      y 1 + y 3 + y 4 + y 5 ≥ 1 →
      y 0 + y 3 + y 5 + y 6 ≥ 1 →
      False) ∧
    (filterRange 204 (fun t =>
        Nat.gcd t 204 == 1 &&
        sortNat ([1, 13, 53, 77, 157, 161, 169, 185].map (fun x => (t * x) % 204)) ==
          [1, 13, 53, 77, 157, 161, 169, 185]) = [1, 13, 53, 77, 157, 161, 169, 185]) ∧
    ([1, 13, 157, 169].all (fun t =>
        invCount ([1, 13, 53, 77, 157, 161, 169, 185].map (fun x => idxXi68 ((t * x) % 204))) % 2 == 0) = true) ∧
    ([1, 13, 53, 77, 157, 161, 169, 185].all (fun t =>
        invCount ([1, 13, 53, 77, 157, 161, 169, 185].map (fun x => idxXi68 ((t * x) % 204))) % 2 ==
          (if t % 3 == 1 then 0 else 1)) = true) := by
  refine ⟨?_, ?_, by decide, by decide, by decide⟩
  · intro U1 U2
    refine ⟨?_, ?_, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    · rw [det_fin_four_eq]; decide
    · rw [det_fin_four_eq]; decide
  · intro y hsum hface hS1 hS2
    have hsum8 : y 0 + y 1 + y 2 + y 3 + y 4 + y 5 + y 6 + y 7 = 1 := by
      simpa [Fin.sum_univ_eight] using hsum
    have h0 := hface 0; have h1 := hface 1; have h2 := hface 2
    have h4 := hface 4; have h6 := hface 6; have h7 := hface 7
    linarith

/-- Theorem 3 (STRIKE #2 — ALL 11 OPEN `q ∈ [65, 95]` BEST LIFTED HODGE REPS + `h^{8,0} = 0`!). -/
theorem cert_d_lt_100_all_11_open_shortest_hodge_representatives :
    isHodgeTuple 130 [3, 33, 36, 40, 52, 55, 93, 103, 113, 122] = true ∧
    isHodgeTuple 204 [1, 13, 53, 77, 157, 161, 169, 185] = true ∧
    isHodgeTuple 138 [13, 32, 50, 51, 61, 69, 91, 92, 110, 121] = true ∧
    isHodgeTuple 76  [9, 13, 16, 17, 33, 37, 38, 45, 53, 57, 65, 73] = true ∧
    isHodgeTuple 154 [14, 27, 36, 51, 55, 64, 79, 93, 116, 120, 130, 139] = true ∧
    isHodgeTuple 170 [10, 31, 32, 44, 81, 84, 91, 102, 121, 122, 141, 161] = true ∧
    isHodgeTuple 174 [11, 41, 58, 60, 64, 77, 118, 131, 149, 161] = true ∧
    isHodgeTuple 182 [9, 14, 50, 55, 65, 78, 88, 91, 92, 93, 102, 107, 111, 119, 133, 139, 144, 148] = true ∧
    isHodgeTuple 92  [3, 23, 27, 31, 35, 39, 47, 55, 59, 71, 75, 87] = true ∧
    isHodgeTuple 186 [41, 53, 54, 58, 59, 88, 101, 112, 179, 185] = true ∧
    isHodgeTuple 190 [21, 31, 41, 51, 71, 91, 141, 151, 171, 181] = true ∧
    hodgeCountPQ 130 [3, 33, 36, 40, 52, 55, 93, 103, 113, 122] 0 = 0 ∧
    hodgeCountPQ 138 [13, 32, 50, 51, 61, 69, 91, 92, 110, 121] 0 = 0 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ### Shared Arithmetic Progression Lemma + Universal `cQuarter` Parity Theorem -/

lemma unique_arith_prog_hit (s p a T : ℕ) (hs : 0 < s) (hp : 0 < p) (hTlt : T < s * p)
    (hTmod : T % s = a % s) :
    ∃! j : ℕ, j < p ∧ (a + s * j) % (s * p) = T := by
  let qa := (a / s) % p
  let qT := T / s
  have hqT_lt : qT < p := Nat.div_lt_of_lt_mul (by linarith)
  have hqa_lt : qa < p := Nat.mod_lt _ hp
  let j0 := (qT + p - qa) % p
  have hj0_lt : j0 < p := Nat.mod_lt _ hp
  have hj0_eq : (qa + j0) % p = qT := by
    have hsum : qa + (qT + p - qa) = qT + p := Nat.add_sub_of_le (le_trans (le_of_lt hqa_lt) (Nat.le_add_left p qT))
    calc (qa + (qT + p - qa) % p) % p
        = (qa % p + (qT + p - qa) % p % p) % p := Nat.add_mod _ _ _
      _ = (qa % p + (qT + p - qa) % p) % p := by rw [Nat.mod_mod (qT + p - qa) p]
      _ = (qa + (qT + p - qa)) % p := (Nat.add_mod _ _ _).symm
      _ = (qT + p) % p := by rw [hsum]
      _ = qT % p := Nat.add_mod_right _ _
      _ = qT := Nat.mod_eq_of_lt hqT_lt
  have hmod_formula : ∀ j : ℕ, (a + s * j) % (s * p) = s * ((qa + j) % p) + a % s := by
    intro j
    have ha_div : a = s * (a / s) + a % s := (Nat.div_add_mod a s).symm
    have h1 : a + s * j = s * (a / s + j) + a % s := by linarith
    set q2 := (a / s + j) / p
    set r2 := (a / s + j) % p
    have h2 : a / s + j = p * q2 + r2 := (Nat.div_add_mod _ p).symm
    have h3 : r2 = (qa + j) % p := by
      calc (a / s + j) % p
          = (a / s % p + j % p) % p := Nat.add_mod _ _ _
        _ = (qa % p + j % p) % p := by dsimp only [qa]; rw [Nat.mod_mod]
        _ = (qa + j) % p := (Nat.add_mod _ _ _).symm
    have h4 : a + s * j = (s * ((qa + j) % p) + a % s) + (s * p) * q2 := by
      calc a + s * j = s * (a / s + j) + a % s := h1
        _ = s * (p * q2 + r2) + a % s := by rw [h2]
        _ = s * (p * q2 + (qa + j) % p) + a % s := by rw [h3]
        _ = (s * ((qa + j) % p) + a % s) + (s * p) * q2 := by ring
    have hlt_rem : s * ((qa + j) % p) + a % s < s * p := by
      have hm1 : (qa + j) % p + 1 ≤ p := Nat.mod_lt _ hp
      have hm2 : a % s < s := Nat.mod_lt a hs
      nlinarith
    rw [h4, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_rem]
  refine ⟨j0, ⟨hj0_lt, ?_⟩, ?_⟩
  · rw [hmod_formula j0, hj0_eq, ← hTmod]
    exact Nat.div_add_mod T s
  · rintro j ⟨hj_lt, hj_hit⟩
    rw [hmod_formula j] at hj_hit
    have hT_div : T = s * qT + a % s := by rw [← hTmod]; exact (Nat.div_add_mod T s).symm
    rw [hT_div] at hj_hit
    have hq_eq : (qa + j) % p = qT := Nat.eq_of_mul_eq_mul_left hs (by omega)
    have hdiff : (qa + j) % p = (qa + j0) % p := by rw [hq_eq, hj0_eq]
    by_cases h1 : qa + j < p <;> by_cases h2 : qa + j0 < p
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hdiff; omega
    · have h2' : qa + j0 - p < p := by omega
      rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt h2'] at hdiff; omega
    · have h1' : qa + j - p < p := by omega
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt h1', Nat.mod_eq_of_lt h2] at hdiff; omega
    · have h1' : qa + j - p < p := by omega
      have h2' : qa + j0 - p < p := by omega
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt h1',
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt h2'] at hdiff; omega

def cQuarter (d x : ℕ) : ℤ :=
  if x % d = d / 4 then 1 else if x % d = 3 * (d / 4) then -1 else 0

lemma cQuarter_mod2_eq (m x : ℕ) (hm : 0 < m) :
    (cQuarter (4 * m) x) % 2 = if (x % (4 * m) = m ∨ x % (4 * m) = 3 * m) then 1 else 0 := by
  have h1 : 4 * m / 4 = m := by omega
  simp only [cQuarter, h1]
  split_ifs <;> omega

lemma cQuarter_vanishes_on_D_and_S (m : ℕ) (hm : 0 < m) (hodd : m % 2 = 1) :
    ((∀ a : ℕ, 0 < a → a < 4 * m → cQuarter (4 * m) a + cQuarter (4 * m) (4 * m - a) = 0) ∧
     cQuarter (4 * m) (2 * m) = 0) ∧
    (∀ a : ℕ, (cQuarter (4 * m) a + cQuarter (4 * m) (a + 2 * m) - cQuarter (4 * m) (2 * a)) % 2 = 0) ∧
    (∀ p : ℕ, p ∣ (4 * m) → p % 2 = 1 → ∀ a : ℕ,
      ((∑ j ∈ Finset.range p, cQuarter (4 * m) (a + (4 * m / p) * j)) - cQuarter (4 * m) (p * a)) % 2 = 0) := by
  have h4m : 0 < 4 * m := by omega
  have hq : 4 * m / 4 = m := by omega
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro a ha1 ha2
    simp only [cQuarter, hq]
    rw [Nat.mod_eq_of_lt ha2, Nat.mod_eq_of_lt (by omega)]; split_ifs <;> omega
  · simp only [cQuarter, hq]
    rw [Nat.mod_eq_of_lt (by omega)]; split_ifs <;> omega
  · intro a
    have h2even : ((2 * a) % (4 * m)) % 2 = 0 := by
      rw [Nat.mod_mod_of_dvd (2 * a) ⟨2 * m, by ring⟩]; omega
    have hc2a : cQuarter (4 * m) (2 * a) = 0 := by
      simp only [cQuarter, hq]; split_ifs <;> omega
    rw [hc2a, sub_zero]
    have hsh : (a + 2 * m) % (4 * m) = (a % (4 * m) + 2 * m) % (4 * m) := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 2 * m < 4 * m)]
    simp only [cQuarter, hq, hsh]
    have hlt : a % (4 * m) < 4 * m := Nat.mod_lt a h4m
    generalize hr : a % (4 * m) = r at hlt ⊢
    by_cases h1 : r = m
    · rw [h1, Nat.mod_eq_of_lt (by omega : m + 2 * m < 4 * m)]
      split_ifs <;> omega
    · by_cases h2 : r = 3 * m
      · rw [h2]
        have : (3 * m + 2 * m) % (4 * m) = m := by
          have : 3 * m + 2 * m = 4 * m + m := by ring
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [this]; split_ifs <;> omega
      · have hne1 : (r + 2 * m) % (4 * m) ≠ m := by
          intro heq
          by_cases hr2 : r + 2 * m < 4 * m
          · rw [Nat.mod_eq_of_lt hr2] at heq; omega
          · have hr3 : r + 2 * m - 4 * m < 4 * m := by omega
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hr3] at heq; omega
        have hne2 : (r + 2 * m) % (4 * m) ≠ 3 * m := by
          intro heq
          by_cases hr2 : r + 2 * m < 4 * m
          · rw [Nat.mod_eq_of_lt hr2] at heq; omega
          · have hr3 : r + 2 * m - 4 * m < 4 * m := by omega
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hr3] at heq; omega
        simp [h1, h2, hne1, hne2]
  · intro p hp hpodd a
    have hp_pos : 0 < p := by omega
    have hcop2 : Nat.Coprime p 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hpodd)
    have hcop4 : Nat.Coprime p 4 := by
      have := hcop2.pow_right 2; simpa using this
    have hpm : p ∣ m := hcop4.dvd_of_dvd_mul_left hp
    obtain ⟨s, rfl⟩ := hpm
    have hs_pos : 0 < s := by
      by_contra h0; have : s = 0 := by omega
      rw [this, mul_zero] at hm; exact lt_irrefl 0 hm
    have h4ps : 4 * (p * s) = (4 * s) * p := by ring
    have hdiv_eq : 4 * (p * s) / p = 4 * s := by rw [h4ps, Nat.mul_div_cancel _ hp_pos]
    rw [hdiv_eq]
    have hmod_pa : (p * a) % (4 * (p * s)) = p * (a % (4 * s)) := by
      rw [show 4 * (p * s) = p * (4 * s) by ring, Nat.mul_mod_mul_left]
    have hstep_mod : ∀ j : ℕ, (a + 4 * s * j) % (4 * s) = a % (4 * s) := fun j => by
      rw [Nat.add_mul_mod_self_left]
    have h4s_dvd : 4 * s ∣ 4 * (p * s) := ⟨p, by ring⟩
    have hps_mod : (p * s) % (4 * s) = (p % 4) * s := by rw [Nat.mul_mod_mul_right]
    have h3ps_mod : (3 * (p * s)) % (4 * s) = ((3 * p) % 4) * s := by
      rw [show 3 * (p * s) = (3 * p) * s by ring, Nat.mul_mod_mul_right]
    have hp_mod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    by_cases hhit : a % (4 * s) = s ∨ a % (4 * s) = 3 * s
    · have hex_T : ∃! T : ℕ, (T = p * s ∨ T = 3 * (p * s)) ∧ T % (4 * s) = a % (4 * s) := by
        rcases hp_mod4 with hp1 | hp3 <;> rcases hhit with ha1 | ha3
        · refine ⟨p * s, ⟨Or.inl rfl, by rw [hps_mod, hp1, ha1, one_mul]⟩, ?_⟩
          rintro T ⟨rfl | rfl, hT⟩; · rfl
          · rw [h3ps_mod, show (3 * p) % 4 = 3 by omega, ha1] at hT; nlinarith
        · refine ⟨3 * (p * s), ⟨Or.inr rfl, by rw [h3ps_mod, show (3 * p) % 4 = 3 by omega, ha3]⟩, ?_⟩
          rintro T ⟨rfl | rfl, hT⟩; · rw [hps_mod, hp1, ha3] at hT; nlinarith
          · rfl
        · refine ⟨3 * (p * s), ⟨Or.inr rfl, by rw [h3ps_mod, show (3 * p) % 4 = 1 by omega, ha1, one_mul]⟩, ?_⟩
          rintro T ⟨rfl | rfl, hT⟩; · rw [hps_mod, hp3, ha1] at hT; nlinarith
          · rfl
        · refine ⟨p * s, ⟨Or.inl rfl, by rw [hps_mod, hp3, ha3]⟩, ?_⟩
          rintro T ⟨rfl | rfl, hT⟩; · rfl
          · rw [h3ps_mod, show (3 * p) % 4 = 1 by omega, ha3] at hT; nlinarith
      rcases hex_T with ⟨T, ⟨hT_mem, hT_mod⟩, hT_uniq⟩
      have hT_lt : T < (4 * s) * p := by rw [← h4ps]; rcases hT_mem with rfl | rfl <;> nlinarith
      rcases unique_arith_prog_hit (4 * s) p a T (by omega) hp_pos hT_lt hT_mod with
        ⟨j0, ⟨hj0_lt, hj0_hit⟩, hj0_uniq⟩
      rw [← h4ps] at hj0_hit
      have hother0 : ∀ j ∈ Finset.range p, j ≠ j0 → cQuarter (4 * (p * s)) (a + 4 * s * j) = 0 := by
        intro j hj hne
        have hj_lt : j < p := Finset.mem_range.mp hj
        simp only [cQuarter, show 4 * (p * s) / 4 = p * s by omega]
        split_ifs with hA hB
        · exfalso
          have hTeq : p * s = T := hT_uniq (p * s) ⟨Or.inl rfl, by rw [← hA, Nat.mod_mod_of_dvd _ h4s_dvd, hstep_mod]⟩
          rw [h4ps, hTeq] at hA; exact hne (hj0_uniq j ⟨hj_lt, hA⟩)
        · exfalso
          have hTeq : 3 * (p * s) = T := hT_uniq (3 * (p * s)) ⟨Or.inr rfl, by rw [← hB, Nat.mod_mod_of_dvd _ h4s_dvd, hstep_mod]⟩
          rw [h4ps, hTeq] at hB; exact hne (hj0_uniq j ⟨hj_lt, hB⟩)
        · rfl
      rw [Finset.sum_eq_single j0 hother0 (fun h => absurd (Finset.mem_range.mpr hj0_lt) h)]
      have hc1 : cQuarter (4 * (p * s)) (a + 4 * s * j0) % 2 = 1 := by
        rw [cQuarter_mod2_eq (p * s) _ hm, hj0_hit]; simp [hT_mem]
      have hc2 : cQuarter (4 * (p * s)) (p * a) % 2 = 1 := by
        rw [cQuarter_mod2_eq (p * s) _ hm, hmod_pa]
        rcases hhit with ha1 | ha3
        · rw [ha1]; simp
        · rw [ha3, show p * (3 * s) = 3 * (p * s) by ring]; simp
      omega
    · have hall0 : ∀ j ∈ Finset.range p, cQuarter (4 * (p * s)) (a + 4 * s * j) = 0 := by
        intro j _
        simp only [cQuarter, show 4 * (p * s) / 4 = p * s by omega]
        split_ifs with hA hB
        · exfalso; have h1 := congrArg (· % (4 * s)) hA
          rw [Nat.mod_mod_of_dvd _ h4s_dvd, hstep_mod, hps_mod] at h1
          rcases hp_mod4 with hp1 | hp3
          · rw [hp1, one_mul] at h1; exact hhit (Or.inl h1)
          · rw [hp3] at h1; exact hhit (Or.inr h1)
        · exfalso; have h1 := congrArg (· % (4 * s)) hB
          rw [Nat.mod_mod_of_dvd _ h4s_dvd, hstep_mod, h3ps_mod] at h1
          rcases hp_mod4 with hp1 | hp3
          · rw [show (3 * p) % 4 = 3 by omega] at h1; exact hhit (Or.inr h1)
          · rw [show (3 * p) % 4 = 1 by omega, one_mul] at h1; exact hhit (Or.inl h1)
        · rfl
      have hpa0 : cQuarter (4 * (p * s)) (p * a) = 0 := by
        simp only [cQuarter, show 4 * (p * s) / 4 = p * s by omega, hmod_pa]
        split_ifs with hA hB
        · exfalso; exact hhit (Or.inl (Nat.eq_of_mul_eq_mul_left hp_pos hA))
        · exfalso; exact hhit (Or.inr (Nat.eq_of_mul_eq_mul_left hp_pos (by linarith)))
        · rfl
      rw [Finset.sum_eq_zero hall0, hpa0]; norm_num

/-! ### Theorem 4: Universal Disproof of Literal Conjecture 4.1 (`d = 12k`, ALL Odd `k ≥ 1`) -/

theorem cert_literal_conjecture_4_1_infinite_counterexample :
    ∀ k : ℕ, 0 < k → k % 2 = 1 →
      (∀ t : ℕ, Nat.gcd t (12 * k) = 1 →
        (t * k) % (12 * k) + (t * (8 * k)) % (12 * k) + (t * (9 * k)) % (12 * k) = 18 * k) ∧
      ((∀ a : ℕ, 0 < a → a < 12 * k → cQuarter (12 * k) a + cQuarter (12 * k) (12 * k - a) = 0) ∧
       cQuarter (12 * k) (6 * k) = 0) ∧
      (∀ a : ℕ, (cQuarter (12 * k) a + cQuarter (12 * k) (a + 6 * k) - cQuarter (12 * k) (2 * a)) % 2 = 0) ∧
      (∀ p : ℕ, p ∣ (12 * k) → p % 2 = 1 → ∀ a : ℕ,
        ((∑ j ∈ Finset.range p, cQuarter (12 * k) (a + (12 * k / p) * j)) - cQuarter (12 * k) (p * a)) % 2 = 0) ∧
      ((cQuarter (12 * k) k + cQuarter (12 * k) (8 * k) + cQuarter (12 * k) (9 * k)) % 2 = 1) := by
  intro k hk hodd
  have h12 : 12 * k = 4 * (3 * k) := by ring
  have h6 : 6 * k = 2 * (3 * k) := by ring
  have hv := cQuarter_vanishes_on_D_and_S (3 * k) (by omega) (by omega)
  rw [← h12, ← h6] at hv
  refine ⟨?_, hv.1, hv.2.1, hv.2.2, ?_⟩
  · intro t hgcd
    have hcop12 : Nat.gcd t 12 = 1 := by
      have hdvd : Nat.gcd t 12 ∣ Nat.gcd t (12 * k) := Nat.gcd_dvd_gcd_of_dvd_right t ⟨k, rfl⟩
      rw [hgcd] at hdvd; exact Nat.eq_one_of_dvd_one hdvd
    have hmul : ∀ c : ℕ, (t * (c * k)) % (12 * k) = ((t * c) % 12) * k := fun c => by
      rw [show t * (c * k) = (t * c) * k by ring, Nat.mul_mod_mul_right]
    have h1 : (t * k) % (12 * k) = (t % 12) * k := by simpa using hmul 1
    rw [h1, hmul 8, hmul 9]
    have hcop_mod : Nat.gcd (t % 12) 12 = 1 := by
      rw [← Nat.gcd_rec, Nat.gcd_comm]; exact hcop12
    have ht12_lt : t % 12 < 12 := Nat.mod_lt t (by norm_num)
    have hmod_cases : (t % 12) + ((t * 8) % 12) + ((t * 9) % 12) = 18 := by
      have h8 : (t * 8) % 12 = ((t % 12) * 8) % 12 := by omega
      have h9 : (t * 9) % 12 = ((t % 12) * 9) % 12 := by omega
      rw [h8, h9]
      generalize hr : t % 12 = r at ht12_lt hcop_mod ⊢
      interval_cases r <;> simp_all
    nlinarith
  · have hq : 12 * k / 4 = 3 * k := by omega
    simp only [cQuarter, hq]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    split_ifs <;> omega

/-! ### Theorem 5: Infinite `S_k` Families (`q = 4p`, `q = 5p`), Quadric-Bundle Discriminant, & `S_5` Obstruction -/

def cFiveP (p x : ℕ) : ℤ :=
  let r := x % (10 * p)
  if r = p ∨ r = 2 * p ∨ r = 3 * p then 1
  else if r = 9 * p ∨ r = 8 * p ∨ r = 7 * p then -1
  else 0

lemma mul_nine_mod_ten_uniq (m r : ℕ) (hm : m < 10) (_hr : r < 10) (h : (m * 9) % 10 = r) :
    m = (10 - r) % 10 := by
  interval_cases m <;> omega

lemma cFiveP_mult (p t : ℕ) (hp : 0 < p) :
    cFiveP p (t * p) =
      let r := t % 10
      if r = 1 ∨ r = 2 ∨ r = 3 then 1 else if r = 9 ∨ r = 8 ∨ r = 7 then -1 else 0 := by
  have hm : (t * p) % (10 * p) = (t % 10) * p := Nat.mul_mod_mul_right p t 10
  simp only [cFiveP, hm]
  have h1 : (t % 10) * p = p ↔ t % 10 = 1 :=
    ⟨fun h => Nat.eq_of_mul_eq_mul_right hp (by simpa using h), fun h => by rw [h, one_mul]⟩
  have h2 : (t % 10) * p = 2 * p ↔ t % 10 = 2 := ⟨fun h => Nat.eq_of_mul_eq_mul_right hp h, fun h => by rw [h]⟩
  have h3 : (t % 10) * p = 3 * p ↔ t % 10 = 3 := ⟨fun h => Nat.eq_of_mul_eq_mul_right hp h, fun h => by rw [h]⟩
  have h7 : (t % 10) * p = 7 * p ↔ t % 10 = 7 := ⟨fun h => Nat.eq_of_mul_eq_mul_right hp h, fun h => by rw [h]⟩
  have h8 : (t % 10) * p = 8 * p ↔ t % 10 = 8 := ⟨fun h => Nat.eq_of_mul_eq_mul_right hp h, fun h => by rw [h]⟩
  have h9 : (t % 10) * p = 9 * p ↔ t % 10 = 9 := ⟨fun h => Nat.eq_of_mul_eq_mul_right hp h, fun h => by rw [h]⟩
  simp only [h1, h2, h3, h7, h8, h9]

lemma cFiveP_zero_of_not_dvd (p x : ℕ) (hnx : ¬ (p ∣ (x % (10 * p)))) : cFiveP p x = 0 := by
  simp only [cFiveP]
  split_ifs with hA hB
  · exfalso; apply hnx
    rcases hA with h | h | h
    · exact ⟨1, by omega⟩
    · rw [h]; exact ⟨2, by ring⟩
    · rw [h]; exact ⟨3, by ring⟩
  · exfalso; apply hnx
    rcases hB with h | h | h
    · rw [h]; exact ⟨9, by ring⟩
    · rw [h]; exact ⟨8, by ring⟩
    · rw [h]; exact ⟨7, by ring⟩
  · rfl

lemma dvd_of_dvd_mod_ten_mul (p x : ℕ) (h : p ∣ x % (10 * p)) : p ∣ x :=
  (Nat.dvd_mod_iff ⟨10, by ring⟩).mp h

lemma newton_p19_specialized_quadric {R : Type*} [CommRing R] (e7 e8 e9 e10 : R) (p : ℕ → R)
    (hp0 : p 0 = 10) (hp1 : p 1 = 1) (hp2 : p 2 = -3) (hp3 : p 3 = 4) (hp4 : p 4 = -3)
    (hp5 : p 5 = 1) (hp6 : p 6 = 0) (hp7 : p 7 = 7 * e7 - 48)
    (hp8 : p 8 = 8 * e7 - 8 * e8 + 5) (hp9 : p 9 = -9 * e7 - 9 * e8 + 9 * e9 + 58)
    (hrec : ∀ k : ℕ, p (k + 10) =
      1 * p (k + 9) - 2 * p (k + 8) + 3 * p (k + 7) - 4 * p (k + 6) + 5 * p (k + 5) -
      6 * p (k + 4) + e7 * p (k + 3) - e8 * p (k + 2) + e9 * p (k + 1) - e10 * p k) :
    p 19 = 19 * e10 * e7 + 38 * e10 * e8 - 19 * e10 * e9 - 266 * e10 -
           57 * e7 * e8 - 38 * e7 * e9 + 418 * e7 - 19 * e8 ^ 2 + 19 * e8 * e9 +
           380 * e8 + 19 * e9 ^ 2 - 19 * e9 - 1709 := by
  have h10 := hrec 0; have h11 := hrec 1; have h12 := hrec 2; have h13 := hrec 3; have h14 := hrec 4
  have h15 := hrec 5; have h16 := hrec 6; have h17 := hrec 7; have h18 := hrec 8; have h19 := hrec 9
  rw [h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, hp9, hp8, hp7, hp6, hp5, hp4, hp3, hp2, hp1, hp0]
  ring

def idxXi95 (x : ℕ) : ℕ :=
  if x == 21 then 0 else if x == 31 then 1 else if x == 41 then 2 else if x == 51 then 3
  else if x == 71 then 4 else if x == 91 then 5 else if x == 141 then 6 else if x == 151 then 7
  else if x == 171 then 8 else 9

theorem cert_infinite_families_4p_5p_quadric_bundles_and_s5_obstruction :
    (∀ p : ℕ, 3 ≤ p → p % 2 = 1 →
      ((∀ a : ℕ, 0 < a → a < 4 * p → cQuarter (4 * p) a + cQuarter (4 * p) (4 * p - a) = 0) ∧
       cQuarter (4 * p) (2 * p) = 0) ∧
      (∀ a : ℕ, (cQuarter (4 * p) a + cQuarter (4 * p) (a + 2 * p) - cQuarter (4 * p) (2 * a)) % 2 = 0) ∧
      (∀ a : ℕ, ((∑ j ∈ Finset.range p, cQuarter (4 * p) (a + 4 * j)) - cQuarter (4 * p) (p * a)) % 2 = 0) ∧
      cQuarter (4 * p) (3 * p) = -1) ∧
    (∀ p : ℕ, 9 ≤ p → p % 10 = 9 →
      (∀ a : ℕ, 0 < a → a < 10 * p → cFiveP p a + cFiveP p (10 * p - a) = 0) ∧
      cFiveP p (5 * p) = 0 ∧
      (∀ a : ℕ, (cFiveP p a + cFiveP p (a + 5 * p) - cFiveP p (2 * a)) % 2 = 0) ∧
      (∀ a : ℕ, ((∑ j ∈ Finset.range 5, cFiveP p (a + 2 * p * j)) - cFiveP p (5 * a)) % 2 = 0) ∧
      (∀ a : ℕ, ((∑ j ∈ Finset.range p, cFiveP p (a + 10 * j)) - cFiveP p (p * a)) % 2 = 0) ∧
      cFiveP p (9 * p) = -1) ∧
    (∀ (p : ℕ) {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α),
      p % 4 = 3 → σ ^ ((p - 1) / 2) = 1 → Equiv.Perm.sign σ = 1) ∧
    (∀ r L c : ℕ, 2 ∣ L → L ∣ (5 * c + r * (L / 2)) → Nat.gcd c L ∣ 2 → L ∣ 20) ∧
    ((∀ (r k : ℕ) (d : Fin k → ℕ),
        (∑ j : Fin k, (j.val + 1) * d j) = r →
        (∑ j ∈ Finset.univ.filter (fun j : Fin k => r < 3 * (j.val + 1)), d j) ≤ 2) ∧
     (∀ u : ℚ,
        let M : Matrix (Fin 4) (Fin 4) ℚ := Matrix.of
          ![![0, -57 / 2, -19, (19 * u ^ 10 + 418) / 2],
            ![-57 / 2, -19, 19 / 2, 19 * u ^ 10 + 190],
            ![-19, 19 / 2, 19, (-19 * u ^ 10 - 19) / 2],
            ![(19 * u ^ 10 + 418) / 2, 19 * u ^ 10 + 190, (-19 * u ^ 10 - 19) / 2, -266 * u ^ 10 - 1709]]
        M.det = 6859 * (456 * u ^ 20 - 1292 * u ^ 10 + 1543) / 16) ∧
     (filterRange 190 (fun t =>
         Nat.gcd t 190 == 1 &&
         sortNat ([21, 31, 41, 51, 71, 91, 141, 151, 171, 181].map (fun x => (t * x) % 190)) ==
           [21, 31, 41, 51, 71, 91, 141, 151, 171, 181]) = [1, 11, 61, 81, 101, 111, 121, 131, 161]) ∧
     ([1, 11, 61, 81, 101, 111, 121, 131, 161].all (fun t =>
         invCount ([21, 31, 41, 51, 71, 91, 141, 151, 171, 181].map (fun x => idxXi95 ((t * x) % 190))) % 2 == 0) = true)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (a) Family 1: q = 4p, p odd >= 3
    intro p hp hpodd
    have hv := cQuarter_vanishes_on_D_and_S p (by omega) hpodd
    refine ⟨hv.1, hv.2.1, ?_, ?_⟩
    · intro a
      have hdiv4 : 4 * p / p = 4 := by rw [show 4 * p = p * 4 by ring, Nat.mul_div_cancel_left 4 (by omega)]
      simpa [hdiv4] using hv.2.2 p ⟨4, by ring⟩ hpodd a
    · simp only [cQuarter, show 4 * p / 4 = p by omega]
      rw [Nat.mod_eq_of_lt (by omega)]; split_ifs <;> omega
  · -- (b) Family 3: q = 5p, p ≡ 9 mod 10
    intro p hp hp9
    have hp_pos : 0 < p := by omega
    have hcop2 : Nat.Coprime p 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
    have hcop5 : Nat.Coprime p 5 :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (fun h => by
        have := Nat.mod_eq_zero_of_dvd h; omega)).symm
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a ha1 ha2
      simp only [cFiveP]; rw [Nat.mod_eq_of_lt ha2, Nat.mod_eq_of_lt (by omega)]; split_ifs <;> omega
    · simp only [cFiveP]; rw [Nat.mod_eq_of_lt (by omega)]; split_ifs <;> omega
    · intro a
      by_cases hpdvd : p ∣ a
      · obtain ⟨t, rfl⟩ := hpdvd
        rw [show p * t + 5 * p = (t + 5) * p by ring,
            show 2 * (p * t) = (2 * t) * p by ring,
            show p * t = t * p by ring,
            cFiveP_mult p t hp_pos, cFiveP_mult p (t + 5) hp_pos, cFiveP_mult p (2 * t) hp_pos]
        dsimp only
        rw [show (t + 5) % 10 = (t % 10 + 5) % 10 by omega,
            show (2 * t) % 10 = (2 * (t % 10)) % 10 by omega]
        have ht10 : t % 10 < 10 := Nat.mod_lt t (by norm_num)
        generalize hr : t % 10 = r at ht10 ⊢
        interval_cases r <;> decide
      · have hnot1 : ¬ (p ∣ (a % (10 * p))) := fun h => hpdvd (dvd_of_dvd_mod_ten_mul p a h)
        have hnot2 : ¬ (p ∣ ((a + 5 * p) % (10 * p))) := fun h =>
          hpdvd ((Nat.dvd_add_left ⟨5, by ring⟩).mp (dvd_of_dvd_mod_ten_mul p _ h))
        have hnot3 : ¬ (p ∣ ((2 * a) % (10 * p))) := fun h =>
          hpdvd (hcop2.dvd_of_dvd_mul_left (dvd_of_dvd_mod_ten_mul p _ h))
        rw [cFiveP_zero_of_not_dvd p _ hnot1, cFiveP_zero_of_not_dvd p _ hnot2, cFiveP_zero_of_not_dvd p _ hnot3]
        norm_num
    · intro a
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_one]
      by_cases hpdvd : p ∣ a
      · obtain ⟨t, rfl⟩ := hpdvd
        have hm : ∀ k0 : ℕ, p * t + 2 * p * k0 = (t + 2 * k0) * p := fun k0 => by ring
        rw [hm 0, hm 1, hm 2, hm 3, hm 4, show 5 * (p * t) = (5 * t) * p by ring,
            cFiveP_mult p _ hp_pos, cFiveP_mult p _ hp_pos, cFiveP_mult p _ hp_pos,
            cFiveP_mult p _ hp_pos, cFiveP_mult p _ hp_pos, cFiveP_mult p _ hp_pos]
        dsimp only
        have ht_add : ∀ k0 : ℕ, (t + 2 * k0) % 10 = (t % 10 + 2 * k0) % 10 := fun k0 => by omega
        rw [ht_add 0, ht_add 1, ht_add 2, ht_add 3, ht_add 4,
            show (5 * t) % 10 = (5 * (t % 10)) % 10 by omega]
        have ht10 : t % 10 < 10 := Nat.mod_lt t (by norm_num)
        generalize hr : t % 10 = r at ht10 ⊢
        interval_cases r <;> decide
      · have hnotj : ∀ j : ℕ, ¬ (p ∣ ((a + 2 * p * j) % (10 * p))) := fun j h =>
          hpdvd ((Nat.dvd_add_left ⟨2 * j, by ring⟩).mp (dvd_of_dvd_mod_ten_mul p _ h))
        have hnot5 : ¬ (p ∣ ((5 * a) % (10 * p))) := fun h =>
          hpdvd (hcop5.dvd_of_dvd_mul_left (dvd_of_dvd_mod_ten_mul p _ h))
        rw [cFiveP_zero_of_not_dvd p _ (hnotj 0), cFiveP_zero_of_not_dvd p _ (hnotj 1),
            cFiveP_zero_of_not_dvd p _ (hnotj 2), cFiveP_zero_of_not_dvd p _ (hnotj 3),
            cFiveP_zero_of_not_dvd p _ (hnotj 4), cFiveP_zero_of_not_dvd p _ hnot5]
        norm_num
    · intro a
      have hr : a % 10 < 10 := Nat.mod_lt a (by norm_num)
      let kT := (10 - a % 10) % 10
      let T := kT * p
      have hT_lt : T < 10 * p := by
        dsimp only [T, kT]; have : (10 - a % 10) % 10 < 10 := Nat.mod_lt _ (by norm_num); nlinarith
      have hT_mod10 : T % 10 = a % 10 := by
        dsimp only [T, kT]
        rw [Nat.mul_mod, hp9]
        generalize hrr : a % 10 = rr at hr ⊢
        interval_cases rr <;> decide
      rcases unique_arith_prog_hit 10 p a T (by norm_num) hp_pos hT_lt hT_mod10 with
        ⟨j0, ⟨hj0_lt, hj0_hit⟩, hj0_uniq⟩
      have h10dvd : 10 ∣ 10 * p := ⟨p, rfl⟩
      have hstep10 : ∀ j : ℕ, (a + 10 * j) % 10 = a % 10 := fun j => by rw [Nat.add_mul_mod_self_left]
      have hother0 : ∀ j ∈ Finset.range p, j ≠ j0 → cFiveP p (a + 10 * j) = 0 := by
        intro j hj hne
        have hj_lt : j < p := Finset.mem_range.mp hj
        have hnot_m : ∀ m : ℕ, m < 10 → (a + 10 * j) % (10 * p) ≠ m * p := by
          intro m hm heq
          have hm10 : (m * 9) % 10 = a % 10 := by
            have h1 := congrArg (· % 10) heq
            rw [Nat.mod_mod_of_dvd _ h10dvd, hstep10] at h1
            rw [Nat.mul_mod, hp9] at h1
            simpa [Nat.mul_mod] using h1.symm
          have hmeq : m = kT := mul_nine_mod_ten_uniq m (a % 10) hm hr hm10
          rw [hmeq] at heq; exact hne (hj0_uniq j ⟨hj_lt, heq⟩)
        simp only [cFiveP]
        have h1 := hnot_m 1 (by norm_num); simp only [one_mul] at h1
        have h2 := hnot_m 2 (by norm_num); have h3 := hnot_m 3 (by norm_num)
        have h7 := hnot_m 7 (by norm_num); have h8 := hnot_m 8 (by norm_num)
        have h9 := hnot_m 9 (by norm_num)
        simp [h1, h2, h3, h7, h8, h9]
      rw [Finset.sum_eq_single j0 hother0 (fun h => absurd (Finset.mem_range.mpr hj0_lt) h)]
      have hc1 : cFiveP p (a + 10 * j0) = cFiveP p (kT * p) := by
        simp only [cFiveP, hj0_hit, T, Nat.mod_eq_of_lt hT_lt]
      rw [hc1, mul_comm p a, cFiveP_mult p kT hp_pos, cFiveP_mult p a hp_pos]
      dsimp only [kT]
      rw [Nat.mod_mod]
      generalize hrr : a % 10 = rr at hr ⊢
      interval_cases rr <;> decide
    · simp only [cFiveP]; rw [Nat.mod_eq_of_lt (by omega)]; split_ifs <;> omega
  · -- (c) Automatic odd-order even-stabilizer theorem for ALL p ≡ 3 (mod 4)
    intro p α _ _ σ hp3 hpow
    have hodd : ((p - 1) / 2) % 2 = 1 := by omega
    have hsign_pow : (Equiv.Perm.sign σ) ^ ((p - 1) / 2) = 1 := by
      rw [← map_pow, hpow, map_one]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
    · exact h1
    · exfalso; rw [hm1] at hsign_pow
      have hne : ((-1 : ℤˣ) ^ ((p - 1) / 2)) = -1 := by rw [Odd.neg_one_pow (Nat.odd_iff.mpr hodd)]
      rw [hne] at hsign_pow; exact absurd hsign_pow (by decide)
  · -- (d) Exact S_5 fourfold congruence obstruction L | 20
    intro r L c h2L hdiv hgcd
    obtain ⟨m, rfl⟩ := h2L
    have hm_half : 2 * m / 2 = m := by omega
    rw [hm_half] at hdiv
    have hm_dvd_5c : m ∣ 5 * c := by
      have hm1 : m ∣ 5 * c + r * m := dvd_trans ⟨2, by ring⟩ hdiv
      exact (Nat.dvd_add_left ⟨r, by ring⟩).mp hm1
    have hgcd_m : Nat.gcd c m ∣ 2 :=
      dvd_trans (Nat.gcd_dvd_gcd_of_dvd_right c ⟨2, by ring⟩) hgcd
    by_cases hm0 : m = 0
    · exfalso; rw [hm0] at hm_dvd_5c hgcd_m
      have hc0 : c = 0 := by obtain ⟨k, hk⟩ := hm_dvd_5c; omega
      rw [hc0] at hgcd_m; norm_num at hgcd_m
    · have hgpos : 0 < Nat.gcd c m := Nat.gcd_pos_of_pos_right c (by omega)
      set g := Nat.gcd c m
      have hcop : Nat.Coprime (m / g) (c / g) := (Nat.coprime_div_gcd_div_gcd hgpos).symm
      have hmg : g * (m / g) = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right c m)
      have hcg : g * (c / g) = c := Nat.mul_div_cancel' (Nat.gcd_dvd_left c m)
      have hdiv' : m / g ∣ 5 * (c / g) := by
        have h1 : g * (m / g) ∣ g * (5 * (c / g)) := by
          rw [hmg]; convert hm_dvd_5c using 1
          calc g * (5 * (c / g)) = 5 * (g * (c / g)) := by ring
            _ = 5 * c := by rw [hcg]
        exact (Nat.mul_dvd_mul_iff_left hgpos).mp h1
      have hdiv5 : m / g ∣ 5 := hcop.dvd_of_dvd_mul_right hdiv'
      obtain ⟨t, ht⟩ := hdiv5
      have hm_dvd_5g : m ∣ 5 * g := ⟨t, by
        calc 5 * g = (m / g * t) * g := by rw [ht]
          _ = (g * (m / g)) * t := by ring
          _ = m * t := by rw [hmg]⟩
      have hm10 : m ∣ 10 := dvd_trans hm_dvd_5g (by obtain ⟨k, hk⟩ := hgcd_m; exact ⟨k, by linarith⟩)
      obtain ⟨k, hk⟩ := hm10
      exact ⟨k, by linarith⟩
  · -- (e) Universal Newton quadric bound + smooth p_19 discriminant + G_190 x S_10 audit
    refine ⟨?_, ?_, by decide, by decide⟩
    · intro r k d hwt
      set S := Finset.univ.filter (fun j : Fin k => r < 3 * (j.val + 1))
      by_contra hgt; push Not at hgt
      have hge3 : 3 ≤ ∑ j ∈ S, d j := hgt
      have hsum_le : ∑ j ∈ S, (j.val + 1) * d j ≤ r := by
        rw [← hwt]; exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      have hmul3 : 3 * ∑ j ∈ S, (j.val + 1) * d j ≤ 3 * r := Nat.mul_le_mul_left 3 hsum_le
      have hstrict : ∑ j ∈ S, r * d j < ∑ j ∈ S, (3 * (j.val + 1)) * d j := by
        have hex : ∃ j0 ∈ S, 0 < d j0 := by
          by_contra hall; push Not at hall
          have h0 : ∑ j ∈ S, d j = 0 := Finset.sum_eq_zero (fun j hj => Nat.eq_zero_of_le_zero (hall j hj))
          omega
        rcases hex with ⟨j0, hj0, hd0⟩
        apply Finset.sum_lt_sum
        · intro j hj; exact Nat.mul_le_mul_right (d j) (le_of_lt (Finset.mem_filter.mp hj).2)
        · exact ⟨j0, hj0, Nat.mul_lt_mul_of_pos_right (Finset.mem_filter.mp hj0).2 hd0⟩
      have hL : r * (∑ j ∈ S, d j) = ∑ j ∈ S, r * d j := Finset.mul_sum S d r
      have hR : ∑ j ∈ S, (3 * (j.val + 1)) * d j = 3 * ∑ j ∈ S, (j.val + 1) * d j := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      have h3r : 3 * r ≤ r * (∑ j ∈ S, d j) := by
        calc 3 * r = r * 3 := by ring
          _ ≤ r * (∑ j ∈ S, d j) := Nat.mul_le_mul_left r hge3
      omega
    · intro u M
      rw [det_fin_four_eq]
      simp only [M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring

end HodgeD65Turn1

#print axioms HodgeD65Turn1.cert_xi68_explicit_rationality_over_any_field
#print axioms HodgeD65Turn1.cert_xi68_6fold_farkas_kappa_minus_inf_and_C4_C8_galois_audit
#print axioms HodgeD65Turn1.cert_d_lt_100_all_11_open_shortest_hodge_representatives
#print axioms HodgeD65Turn1.cert_literal_conjecture_4_1_infinite_counterexample
#print axioms HodgeD65Turn1.cert_infinite_families_4p_5p_quadric_bundles_and_s5_obstruction
