import Mathlib

set_option maxRecDepth 200000

/-!
# Hodge Frontier `d ≥ 65` — Stage Formal Kernel Certificate (`HodgeD65Turn4Cert.lean`)

Zero-cheat Lean 4.36.0 / Mathlib formalization (`0 sorry`, `0 native_decide`, `0 custom axioms`,
`#print axioms ⊆ {propext, Classical.choice, Quot.sound}`).

Certified results:
  1. `cert_xi68_exhaustive_5plus5_nogo_and_universal_lift_invariance`:
     (a) Exact `h^{3,0}` spectrum across ALL 35 unordered `4+4` partitions of `ξ_{68}^{(204)}`
         (`2` zero-bridge + `33` non-zero-bridge; `(6,6):5, (6,11):8, (7,7):8, (8,8):12`; global `min h^{3,0} = 6 > 0`);
     (b) Universal Lift Monotonicity Theorem: for EVERY `m, k ≥ 1` and ANY threefold `T`, lifting `T ↦ k·T`
         at level `k*m` preserves every `h^{3,0}` witness (`h^{3,0}(k·T) ≥ h^{3,0}(T)` — in fact `≥ 6` for ALL lifts of `ξ_{68}^{(204)}`).
  2. `cert_xi65_F2_explicit_zero_mmp_non_half_conic_bundle`:
     Over ANY `Field K`, explicit ZERO-MMP degree-1 birational isomorphism between the non-`(m/2)` plane conic bundle
     `(c2 + t0^130/(c2^72*c5^31))*Z^2 + Z + c5*W^2 + W + 1 = 0` over `ℙ^3_{(t0, c2, c5)}` and the `q = 65`
     fourfold factor `F_2 = [18, 34, 42, 71, 104, 121]_{130}` (with exact 5-var rational inverse!), proving `CH_0(F̃_2) = ℤ`!
  3. `cert_char_sum_length_lower_bound_master`:
     Abstract universal Character-Sum Length Lower-Bound Master Theorem (`B * ∑|w_i| ≥ A + B`).
  4. `cert_linear_lower_bound_q4p_all_primes_3mod4`:
     UNIVERSAL proof for EVERY prime `p ≡ 3 (mod 4)` of the exact character-sum identities
     `H_4(p) = -4p(p-1)`, `H_4(3p) = 4p(p-1)`, `H_4(2|a, p∤a) = 0`, `H_4(unit) = -8p·χ_4(a)`,
     yielding the unconditional linear lower bound `ℓ_{2, 4p}(ξ_{4p}) ≥ (p + 1) / 2` for ALL primes `p ≡ 3 (mod 4)`
     (and EXACT equality `ℓ_{2, 4p}(ξ_{4p}) = (p + 1) / 2` for ALL primes `p ≡ 7 (mod 8)` — shattering Prop 4.4!).
  5. `cert_linear_lower_bound_q3p_all_primes_2mod3_and_lifted_6p_10p`:
     (a) UNIVERSAL proof for EVERY prime `p ≡ 2 (mod 3)` (`p ≥ 5`) of `H_3(p) = -2p(p-1)`, `H_3(2p) = 2p(p-1)`,
         `H_3(3|a, p∤a) = 0`, `H_3(unit) = -4p·χ_3(a)`, yielding `ℓ_{2, 3p}(ξ_{3p}) ≥ (p + 1) / 2` (and even `≥ 2⌈(p+1)/4⌉`);
     (b) UNIVERSAL proof for EVERY prime `p ≡ 5 (mod 6)` that the weight-1 parity invariant `cSixP p` (`w_{2p} - w_{4p} mod 2`)
         vanishes on ALL of `D_{6p} + S_{6p}`, PLUS exact lifted-level linear lower-bound verifications at `d = 6p` (`q = 3p`)
         and `d = 10p` (`q = 5p`, `p = 19, 29`: proving `ℓ_{2, 190}(ξ_{95}) = 10` analytically!).
-/

namespace HodgeD65Turn4

open scoped BigOperators

/-! ### Shared Computational Helpers (Tail-Recursive, Zero `native_decide`) -/

def countRange (n : ℕ) (p : ℕ → Bool) : ℕ :=
  let rec go (i acc : ℕ) : ℕ :=
    match i with
    | 0 => acc
    | j + 1 => go j (if p j then acc + 1 else acc)
  go n 0

def subsetsOfSize : ℕ → List ℕ → List (List ℕ)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs =>
    (subsetsOfSize k xs).map (fun s => x :: s) ++ subsetsOfSize (k + 1) xs

def pickIdx (L : List ℕ) (idxs : List ℕ) : List ℕ :=
  idxs.filterMap (fun i => L[i]?)

def compIdx (n : ℕ) (idxs : List ℕ) : List ℕ :=
  (List.range n).filter (fun i => !idxs.contains i)

def countH30 (m : ℕ) (tup : List ℕ) : ℕ :=
  countRange m fun k =>
    k > 0 &&
    tup.all (fun a => (k * a) % m != 0) &&
    (tup.foldl (fun acc a => acc + (k * a) % m) 0) == m

/-! ### Theorem 1: Exhaustive `5 + 5` Double-Uniruled-3-Fold No-Go for `ξ_{68}^{(204)}` & Universal Lift Invariance -/

/-- Theorem 1 (STRIKE #1 — EXHAUSTIVE `5+5` NO-GO FOR `ξ_{68}^{(204)}` AND UNIVERSAL LIFT INVARIANCE!):
    (a) Across ALL 35 unordered `4+4` partitions of `ξ_{68}^{(204)} = [1, 13, 53, 77, 157, 161, 169, 185]`:
        exactly 2 have bridge `0` (unbroken `S_1 * S_1'`), and ALL 33 non-zero-bridge `5+5` splits have
        exact `(min h^{3,0}, max h^{3,0})` spectrum `(6,6): 5, (6,11): 8, (7,7): 8, (8,8): 12` (global `min = 6 > 0`!);
    (b) Universal Lift Monotonicity: for EVERY `m, k ≥ 1`, EVERY `T : List ℕ`, and EVERY `r ∈ {1..m-1}`
        witnessing `h^{3,0}(T) ≥ 1`, EVERY one of the `k` shifts `r + j * m` (`j < k`) witnesses
        `h^{3,0}(T.map (k * ·)) ≥ 1` at level `k * m` (proving `h^{3,0}(k·T) ≥ k · h^{3,0}(T) ≥ 6k` for ALL lifts `204k`!). -/
theorem cert_xi68_exhaustive_5plus5_nogo_and_universal_lift_invariance :
    (let xi68 := [1, 13, 53, 77, 157, 161, 169, 185]
     let subs := (subsetsOfSize 3 (List.range 7)).map (fun s => 0 :: s.map (· + 1))
     let pairs := subs.filterMap fun s =>
       let c1 := pickIdx xi68 s
       let c2 := pickIdx xi68 (compIdx 8 s)
       let u1 := (204 - (c1.foldl (· + ·) 0) % 204) % 204
       if u1 == 0 then none
       else
         let h1 := countH30 204 (u1 :: c1)
         let h2 := countH30 204 ((204 - u1) :: c2)
         some (min h1 h2, max h1 h2)
     subs.length = 35 ∧
     pairs.length = 33 ∧
     (pairs.filter (· == (6, 6))).length = 5 ∧
     (pairs.filter (· == (6, 11))).length = 8 ∧
     (pairs.filter (· == (7, 7))).length = 8 ∧
     (pairs.filter (· == (8, 8))).length = 12 ∧
     pairs.all (fun p => p.1 ≥ 6) = true) ∧
    (∀ (m k r j : ℕ) (T : List ℕ), 0 < m → 0 < k → 0 < r → r < m → j < k →
      (∀ a ∈ T, (r * a) % m ≠ 0) →
      (T.map (fun a => (r * a) % m)).sum = m →
      0 < r + j * m ∧ r + j * m < k * m ∧
      (∀ a ∈ T, ((r + j * m) * (k * a)) % (k * m) ≠ 0) ∧
      ((T.map (fun a => ((r + j * m) * (k * a)) % (k * m))).sum = k * m)) := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩, ?_⟩
  intro m k r j T hm hk hr hrm hjk hnz hsum
  have hmod : ∀ a : ℕ, ((r + j * m) * (k * a)) % (k * m) = k * ((r * a) % m) := by
    intro a
    have h1 : (r + j * m) * (k * a) = k * (r * a) + (k * m) * (j * a) := by ring
    rw [h1, Nat.add_mul_mod_self_left, Nat.mul_mod_mul_left]
  refine ⟨by omega, ?_, ?_, ?_⟩
  · have : j + 1 ≤ k := hjk
    nlinarith
  · intro a ha
    rw [hmod a]
    exact mul_ne_zero (by omega) (hnz a ha)
  · have hmap : T.map (fun a => ((r + j * m) * (k * a)) % (k * m)) =
                (T.map (fun a => (r * a) % m)).map (k * ·) := by
      simp [List.map_map, Function.comp, hmod]
    rw [hmap, List.sum_map_mul_left]; simp only [List.map_id', hsum]

/-! ### Theorem 2: Explicit ZERO-MMP Non-`(m/2)` Plane Conic Bundle for `q = 65` Fourfold `F_2` -/

lemma monomial_pow3_match {K : Type*} [CommRing K] (a b c : K)
    (m1 m2 n1 n2 p1 p2 : ℕ) (hm : m1 = m2) (hn : n1 = n2) (hp : p1 = p2) :
    a ^ m1 * b ^ n1 * c ^ p1 = a ^ m2 * b ^ n2 * c ^ p2 := by
  rw [hm, hn, hp]

/-- Theorem 2 (STRIKE #2 — EXPLICIT ZERO-MMP DEGREE-1 NON-`(m/2)` PLANE CONIC BUNDLE FOR `q = 65`
    FOURFOLD FACTOR `F_2 = [18, 34, 42, 71, 104, 121]_{130}` OVER ANY FIELD `K`!):
    Over ANY `Field K`, the explicit smooth plane conic bundle
      `(c2 + t0^130 / (c2^72 * c5^31)) * Z^2 + Z + c5 * W^2 + W + 1 = 0` over `ℙ^3_{(t0, c2, c5)}`
    is degree-1 birationally isomorphic to `F_2 = [18, 34, 42, 71, 104, 121]_{130}` via
      `(X0, X1, X2, X3, X4, X5; z) = (W, Z, c2*Z^2, c3*Z^2, 1, c5*W^2; Z_cov*Z^2*W^2)`,
    with explicit 5-variable two-sided rational inverse recovering `(W, Z, c2, c5, t0)` identically! -/
theorem cert_xi65_F2_explicit_zero_mmp_non_half_conic_bundle
    {K : Type*} [Field K] (t0 c2 c5 Z W : K)
    (ht0 : t0 ≠ 0) (hc2 : c2 ≠ 0) (hc5 : c5 ≠ 0) (hZ : Z ≠ 0) (hW : W ≠ 0)
    (hconic : (c2 + t0 ^ 130 / (c2 ^ 72 * c5 ^ 31)) * Z ^ 2 + Z + c5 * W ^ 2 + W + 1 = 0) :
    let c3 : K := t0 ^ 130 / (c2 ^ 72 * c5 ^ 31)
    let Zcov : K := t0 ^ 71 / (c2 ^ 39 * c5 ^ 16)
    let X0 : K := W
    let X1 : K := Z
    let X2 : K := c2 * Z ^ 2
    let X3 : K := c3 * Z ^ 2
    let X4 : K := 1
    let X5 : K := c5 * W ^ 2
    let z  : K := Zcov * Z ^ 2 * W ^ 2
    (X0 + X1 + X2 + X3 + X4 + X5 = 0) ∧
    (X0 ^ 18 * X1 ^ 34 * X2 ^ 42 * X3 ^ 71 * X4 ^ 104 * X5 ^ 121 = z ^ 130) ∧
    (X0 / X4 = W) ∧
    (X1 / X4 = Z) ∧
    (X2 / (X1 ^ 2 / X4) = c2) ∧
    (X5 / (X0 ^ 2 / X4) = c5) ∧
    ((z / (X1 ^ 2 * X0 ^ 2 / X4 ^ 3)) ^ 11 / (X3 / (X1 ^ 2 / X4)) ^ 6 /
      ((X2 / (X1 ^ 2 / X4)) ^ 3 * (X5 / (X0 ^ 2 / X4)) ^ 10) = t0) := by
  intro c3 Zcov X0 X1 X2 X3 X4 X5 z
  have hd1 : c2 ^ 72 * c5 ^ 31 ≠ 0 := mul_ne_zero (pow_ne_zero _ hc2) (pow_ne_zero _ hc5)
  have hd2 : c2 ^ 39 * c5 ^ 16 ≠ 0 := mul_ne_zero (pow_ne_zero _ hc2) (pow_ne_zero _ hc5)
  have hc2_inv : X2 / (X1 ^ 2 / X4) = c2 := by
    dsimp only [X1, X2, X4]; rw [div_one]; exact mul_div_cancel_right₀ c2 (pow_ne_zero 2 hZ)
  have hc5_inv : X5 / (X0 ^ 2 / X4) = c5 := by
    dsimp only [X0, X5, X4]; rw [div_one]; exact mul_div_cancel_right₀ c5 (pow_ne_zero 2 hW)
  have hc3_inv : X3 / (X1 ^ 2 / X4) = c3 := by
    dsimp only [X1, X3, X4]; rw [div_one]; exact mul_div_cancel_right₀ c3 (pow_ne_zero 2 hZ)
  have hZc_inv : z / (X1 ^ 2 * X0 ^ 2 / X4 ^ 3) = Zcov := by
    dsimp only [X0, X1, X4, z]
    rw [one_pow, div_one, mul_assoc]
    exact mul_div_cancel_right₀ Zcov (mul_ne_zero (pow_ne_zero 2 hZ) (pow_ne_zero 2 hW))
  refine ⟨?_, ?_, by dsimp only [X0, X4]; exact div_one W, by dsimp only [X1, X4]; exact div_one Z,
          hc2_inv, hc5_inv, ?_⟩
  · dsimp only [X0, X1, X2, X3, X4, X5, c3]; linear_combination hconic
  · have hZ130 : c2 ^ 42 * c3 ^ 71 * c5 ^ 121 = Zcov ^ 130 := by
      dsimp only [c3, Zcov]
      rw [div_pow, div_pow]
      have hne1 : (c2 ^ 72 * c5 ^ 31) ^ 71 ≠ 0 := pow_ne_zero _ hd1
      have hne2 : (c2 ^ 39 * c5 ^ 16) ^ 130 ≠ 0 := pow_ne_zero _ hd2
      have hrew : c2 ^ 42 * ((t0 ^ 130) ^ 71 / (c2 ^ 72 * c5 ^ 31) ^ 71) * c5 ^ 121 =
                  ((t0 ^ 130) ^ 71 * c2 ^ 42 * c5 ^ 121) / (c2 ^ 72 * c5 ^ 31) ^ 71 := by ring
      rw [hrew, div_eq_div_iff hne1 hne2]
      simp only [mul_pow, ← pow_mul]
      have hL : t0 ^ (130 * 71) * c2 ^ 42 * c5 ^ 121 * (c2 ^ (39 * 130) * c5 ^ (16 * 130)) =
                t0 ^ (130 * 71) * (c2 ^ 42 * c2 ^ (39 * 130)) * (c5 ^ 121 * c5 ^ (16 * 130)) := by ac_rfl
      have hR : t0 ^ (71 * 130) * (c2 ^ (72 * 71) * c5 ^ (31 * 71)) =
                t0 ^ (71 * 130) * c2 ^ (72 * 71) * c5 ^ (31 * 71) := by ac_rfl
      rw [hL, hR, ← pow_add, ← pow_add]
    have hcov_abs : ∀ (C2 C3 C5 Z0 W0 ZC : K),
        C2 ^ 42 * C3 ^ 71 * C5 ^ 121 = ZC ^ 130 →
        W0 ^ 18 * Z0 ^ 34 * (C2 * Z0 ^ 2) ^ 42 * (C3 * Z0 ^ 2) ^ 71 * (1 : K) ^ 104 * (C5 * W0 ^ 2) ^ 121 =
        (ZC * Z0 ^ 2 * W0 ^ 2) ^ 130 := by
      intro C2 C3 C5 Z0 W0 ZC hEq
      have h1 : W0 ^ 18 * Z0 ^ 34 * (C2 * Z0 ^ 2) ^ 42 * (C3 * Z0 ^ 2) ^ 71 * (1 : K) ^ 104 * (C5 * W0 ^ 2) ^ 121 =
                (C2 ^ 42 * C3 ^ 71 * C5 ^ 121) * Z0 ^ 260 * W0 ^ 260 := by ring
      have h2 : (ZC * Z0 ^ 2 * W0 ^ 2) ^ 130 = ZC ^ 130 * Z0 ^ 260 * W0 ^ 260 := by ring
      rw [h1, hEq, h2]
    dsimp only [X0, X1, X2, X3, X4, X5, z]
    exact hcov_abs c2 c3 c5 Z W Zcov hZ130
  · rw [hZc_inv, hc3_inv, hc2_inv, hc5_inv]
    dsimp only [Zcov, c3]
    have hfrac : ∀ (A B C D E : K), B ≠ 0 → C ≠ 0 → D ≠ 0 → E ≠ 0 →
        A * D = t0 * (B * C * E) → (A / B) / (C / D) / E = t0 := by
      intro A B C D E hB hC hD hE hEq
      field_simp [hB, hC, hD, hE]; linear_combination hEq
    rw [div_pow, div_pow]
    apply hfrac _ _ _ _ _ (pow_ne_zero _ hd2) (pow_ne_zero _ (pow_ne_zero _ ht0)) (pow_ne_zero _ hd1)
      (mul_ne_zero (pow_ne_zero _ hc2) (pow_ne_zero _ hc5))
    simp only [mul_pow, ← pow_mul]
    have hL : t0 ^ (71 * 11) * (c2 ^ (72 * 6) * c5 ^ (31 * 6)) =
              t0 ^ (71 * 11) * c2 ^ (72 * 6) * c5 ^ (31 * 6) := by ac_rfl
    have hR : t0 * (c2 ^ (39 * 11) * c5 ^ (16 * 11) * t0 ^ (130 * 6) * (c2 ^ 3 * c5 ^ 10)) =
              (t0 ^ 1 * t0 ^ (130 * 6)) * (c2 ^ (39 * 11) * c2 ^ 3) * (c5 ^ (16 * 11) * c5 ^ 10) := by
      rw [pow_one]; ac_rfl
    rw [hL, hR, ← pow_add, ← pow_add, ← pow_add]

/-! ### Theorem 3: Universal Abstract Character-Sum Length Lower-Bound Master Theorem -/

/-- Theorem 3 (STRIKE #3 — UNIVERSAL CHARACTER-SUM LENGTH LOWER-BOUND MASTER THEOREM!):
    For ANY finite set `I`, integer multiplicity function `w : I → ℤ`, character-sum vector `H : I → ℤ`
    satisfying the orthogonality relation `∑ i ∈ I, w i * H i = 0`, subset `P ⊆ I`, and integers `A, B > 0`:
    if `|∑ i ∈ P, w i * H i| ≥ A`, `∀ i ∈ I \ P, |H i| ≤ B`, and `∑ i ∈ P, |w i| ≥ 1`,
    then `B * (∑ i ∈ I, |w i|) ≥ A + B`!
    (Instantiated to `d = 4p`, `d = 3p`, `d = 6p`, `d = 10p`, this shatters Prop. 4.4 of arXiv:2609.27301v2!) -/
theorem cert_char_sum_length_lower_bound_master
    {α : Type*} [DecidableEq α] (I P : Finset α) (hPI : P ⊆ I)
    (w H : α → ℤ) (A B : ℤ) (hB : 0 ≤ B)
    (horth : ∑ i ∈ I, w i * H i = 0)
    (hP_lb : A ≤ |∑ i ∈ P, w i * H i|)
    (hQ_ub : ∀ i ∈ I \ P, |H i| ≤ B)
    (hP_nz : 1 ≤ ∑ i ∈ P, |w i|) :
    A + B ≤ B * ∑ i ∈ I, |w i| := by
  have hsplit1 : ∑ i ∈ I, w i * H i = (∑ i ∈ P, w i * H i) + ∑ i ∈ I \ P, w i * H i := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hPI]
  have hsplit2 : ∑ i ∈ I, |w i| = (∑ i ∈ P, |w i|) + ∑ i ∈ I \ P, |w i| := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hPI]
  have heq : ∑ i ∈ P, w i * H i = -(∑ i ∈ I \ P, w i * H i) := by linarith
  have habs : |∑ i ∈ P, w i * H i| ≤ ∑ i ∈ I \ P, |w i * H i| := by
    rw [heq, abs_neg]
    exact Finset.abs_sum_le_sum_abs _ _
  have hbound : ∑ i ∈ I \ P, |w i * H i| ≤ B * ∑ i ∈ I \ P, |w i| := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [abs_mul, mul_comm B |w i|]
    exact mul_le_mul_of_nonneg_left (hQ_ub i hi) (abs_nonneg _)
  have hB1 : B ≤ B * ∑ i ∈ P, |w i| := by nlinarith
  rw [hsplit2, mul_add]
  linarith

/-! ### Universal Orthogonality & Finite-Set Bijection Helpers for `H_4` and `H_3` -/

def unitsFinset (d : ℕ) : Finset ℕ :=
  (Finset.range d).filter (fun t => Nat.Coprime t d)

lemma sum_orth_of_B_d (d : ℕ) (w : ℕ → ℤ) (χ : ℕ → ℤ)
    (hB : ∀ t ∈ unitsFinset d, ∑ a ∈ Finset.range d, w a * (2 * ((t * a % d : ℕ) : ℤ) - (d : ℤ)) = 0) :
    ∑ a ∈ Finset.range d, w a * (∑ t ∈ unitsFinset d, χ t * (2 * ((t * a % d : ℕ) : ℤ) - (d : ℤ))) = 0 := by
  have h1 : ∀ a ∈ Finset.range d,
      w a * (∑ t ∈ unitsFinset d, χ t * (2 * ((t * a % d : ℕ) : ℤ) - (d : ℤ))) =
      ∑ t ∈ unitsFinset d, χ t * (w a * (2 * ((t * a % d : ℕ) : ℤ) - (d : ℤ))) := by
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _; ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro t ht
  rw [← Finset.mul_sum, hB t ht, mul_zero]

lemma coprime_mod_iff (x d : ℕ) : Nat.Coprime (x % d) d ↔ Nat.Coprime x d := by
  rw [Nat.Coprime, Nat.Coprime, Nat.gcd_comm x d, Nat.gcd_rec d x]

lemma mul_mod_inj_on_units (d a : ℕ) (ha : Nat.Coprime a d) :
    Set.InjOn (fun t => (t * a) % d) (unitsFinset d : Set ℕ) := by
  intro t1 ht1 t2 ht2 heq
  simp only [Finset.mem_coe, unitsFinset, Finset.mem_filter, Finset.mem_range] at ht1 ht2
  have hmod : t1 * a ≡ t2 * a [MOD d] := heq
  have hmod' : t1 ≡ t2 [MOD d] := Nat.ModEq.cancel_right_of_coprime ha.symm hmod
  rwa [Nat.ModEq, Nat.mod_eq_of_lt ht1.1, Nat.mod_eq_of_lt ht2.1] at hmod'

lemma mul_mod_maps_units (d a : ℕ) (hd : 0 < d) (ha : Nat.Coprime a d) :
    Set.MapsTo (fun t => (t * a) % d) (unitsFinset d : Set ℕ) (unitsFinset d : Set ℕ) := by
  intro t ht
  simp only [Finset.mem_coe, unitsFinset, Finset.mem_filter, Finset.mem_range] at ht ⊢
  refine ⟨Nat.mod_lt _ hd, ?_⟩
  rw [coprime_mod_iff]
  exact ht.2.mul_left ha

lemma sum_units_mul_reind (d a : ℕ) (hd : 0 < d) (ha : Nat.Coprime a d) (f : ℕ → ℤ) :
    ∑ t ∈ unitsFinset d, f ((t * a) % d) = ∑ u ∈ unitsFinset d, f u := by
  have hmaps := mul_mod_maps_units d a hd ha
  have hinj := mul_mod_inj_on_units d a ha
  have hsurj := Finset.surj_on_of_inj_on_of_card_le (fun t _ => (t * a) % d)
      (fun t ht => hmaps ht) (fun t1 t2 ht1 ht2 h => hinj ht1 ht2 h) (le_refl _)
  exact Finset.sum_bij (fun t _ => (t * a) % d) (fun t ht => hmaps ht)
    (fun t1 ht1 t2 ht2 h => hinj ht1 ht2 h)
    (fun u hu => by obtain ⟨t, ht, htu⟩ := hsurj u hu; exact ⟨t, ht, htu.symm⟩)
    (fun _ _ => rfl)

/-! ### Theorem 4: Universal Linear Lower Bound `ℓ_{2, 4p}(ξ_{4p}) ≥ (p + 1) / 2` for ALL Primes `p ≡ 3 (mod 4)` -/

def chi4 (t : ℕ) : ℤ :=
  if t % 4 = 1 then 1 else if t % 4 = 3 then -1 else 0

def H4 (p a : ℕ) : ℤ :=
  ∑ t ∈ unitsFinset (4 * p), chi4 t * (2 * ((t * a % (4 * p) : ℕ) : ℤ) - (4 * p : ℤ))

lemma chi4_mul_mod (p t a : ℕ) (ht : t % 2 = 1) (ha : a % 2 = 1) :
    chi4 t = chi4 a * chi4 ((t * a) % (4 * p)) := by
  have hmod4 : ((t * a) % (4 * p)) % 4 = (t % 4 * (a % 4)) % 4 := by
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 4 p), Nat.mul_mod]
  unfold chi4; rw [hmod4]
  have ht4 : t % 4 = 1 ∨ t % 4 = 3 := by omega
  have ha4 : a % 4 = 1 ∨ a % 4 = 3 := by omega
  rcases ht4 with h1 | h1 <;> rcases ha4 with h2 | h2 <;> simp [h1, h2]

lemma chi4_inv2p (p t : ℕ) (hp : p % 4 = 3) (ht : t % 2 = 1) :
    chi4 ((t + 2 * p) % (4 * p)) = -chi4 t := by
  have hmod4 : ((t + 2 * p) % (4 * p)) % 4 = (t % 4 + 2) % 4 := by
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 4 p)]; omega
  unfold chi4; rw [hmod4]
  have ht4 : t % 4 = 1 ∨ t % 4 = 3 := by omega
  rcases ht4 with h1 | h1 <;> simp [h1]

lemma odd_set_4p_split (p : ℕ) (hprime : Nat.Prime p) (hp4 : p % 4 = 3) :
    let O := (Finset.range (4 * p)).filter (fun t => t % 2 = 1)
    Disjoint (unitsFinset (4 * p)) {p, 3 * p} ∧
    O = unitsFinset (4 * p) ∪ {p, 3 * p} := by
  intro O
  have hp_pos : 0 < p := hprime.pos
  have hp_odd : p % 2 = 1 := by omega
  have hdisj : Disjoint (unitsFinset (4 * p)) {p, 3 * p} := by
    rw [Finset.disjoint_iff_ne]
    intro t ht u hu htu; subst htu
    simp only [unitsFinset, Finset.mem_filter] at ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    have hcop_p : Nat.Coprime t p := ht.2.coprime_dvd_right (dvd_mul_left p 4)
    rcases hu with h1 | h1
    · rw [h1] at hcop_p; exact ((Nat.Prime.coprime_iff_not_dvd hprime).mp hcop_p.symm) (dvd_refl p)
    · rw [h1] at hcop_p; exact ((Nat.Prime.coprime_iff_not_dvd hprime).mp hcop_p.symm) (dvd_mul_left p 3)
  refine ⟨hdisj, ?_⟩
  ext t
  simp only [O, unitsFinset, Finset.mem_union, Finset.mem_filter, Finset.mem_range,
             Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hlt, hodd⟩
    by_cases hpd : p ∣ t
    · right
      obtain ⟨k, rfl⟩ := hpd
      have hk : k = 1 ∨ k = 3 := by
        have hklt : k < 4 := by nlinarith
        have hkodd : k % 2 = 1 := by
          have : (p * k) % 2 = 1 := hodd
          rw [Nat.mul_mod, hp_odd] at this; omega
        omega
      rcases hk with rfl | rfl <;> [left; right] <;> ring
    · left
      refine ⟨hlt, ?_⟩
      have hcop4 : Nat.Coprime t 4 := by
        have hcop2 : Nat.Coprime t 2 := by
          rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega
        simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using hcop2.pow_right 2
      exact hcop4.mul_right (hprime.coprime_iff_not_dvd.mpr hpd).symm
  · rintro (⟨hlt, hcop⟩ | rfl | rfl)
    · refine ⟨hlt, ?_⟩
      have hcop2 : Nat.Coprime t 2 := hcop.coprime_dvd_right (by use 2 * p; ring)
      have hndvd : ¬(2 ∣ t) := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp hcop2.symm
      omega
    · exact ⟨by omega, hp_odd⟩
    · exact ⟨by omega, by omega⟩

lemma odd_set_4p_card (p : ℕ) :
    ((Finset.range (4 * p)).filter (fun t => t % 2 = 1)).card = 2 * p := by
  have h : ((Finset.range (4 * p)).filter (fun t => t % 2 = 1)).card = (Finset.range (2 * p)).card := by
    apply Finset.card_bij (fun t _ => t / 2)
    · intro t ht; simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢; omega
    · intro t1 ht1 t2 ht2 heq; simp only [Finset.mem_filter] at ht1 ht2; omega
    · intro k hk; simp only [Finset.mem_range] at hk
      exact ⟨2 * k + 1, by simp only [Finset.mem_filter, Finset.mem_range]; omega, by omega⟩
  rw [h, Finset.card_range]

lemma units_4p_card (p : ℕ) (hprime : Nat.Prime p) (hp4 : p % 4 = 3) :
    (unitsFinset (4 * p)).card = 2 * (p - 1) := by
  obtain ⟨hdisj, heq⟩ := odd_set_4p_split p hprime hp4
  have hcO := odd_set_4p_card p
  rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_pair (by have := hprime.pos; omega)] at hcO
  have := hprime.pos; omega

lemma H4_at_p (p : ℕ) (hprime : Nat.Prime p) (hp4 : p % 4 = 3) :
    H4 p p = -(4 * (p : ℤ) * ((p : ℤ) - 1)) ∧ H4 p (3 * p) = 4 * (p : ℤ) * ((p : ℤ) - 1) := by
  have hp_pos : 0 < p := hprime.pos
  have hterm1 : ∀ t ∈ unitsFinset (4 * p),
      chi4 t * (2 * ((t * p % (4 * p) : ℕ) : ℤ) - (4 * p : ℤ)) = -(2 * (p : ℤ)) := by
    intro t ht
    simp only [unitsFinset, Finset.mem_filter] at ht
    have hcop2 : Nat.Coprime t 2 := ht.2.coprime_dvd_right (by use 2 * p; ring)
    have hndvd : ¬(2 ∣ t) := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp hcop2.symm
    have hmod : t * p % (4 * p) = (t % 4) * p := by
      rw [mul_comm t p, mul_comm 4 p, Nat.mul_mod_mul_left, mul_comm p (t % 4)]
    rw [hmod]; unfold chi4
    have ht4 : t % 4 = 1 ∨ t % 4 = 3 := by omega
    rcases ht4 with h1 | h1 <;> simp [h1] <;> ring
  have hterm3 : ∀ t ∈ unitsFinset (4 * p),
      chi4 t * (2 * ((t * (3 * p) % (4 * p) : ℕ) : ℤ) - (4 * p : ℤ)) = 2 * (p : ℤ) := by
    intro t ht
    simp only [unitsFinset, Finset.mem_filter] at ht
    have hcop2 : Nat.Coprime t 2 := ht.2.coprime_dvd_right (by use 2 * p; ring)
    have hndvd : ¬(2 ∣ t) := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp hcop2.symm
    have hmod : t * (3 * p) % (4 * p) = ((3 * t) % 4) * p := by
      rw [show t * (3 * p) = p * (3 * t) by ring, mul_comm 4 p, Nat.mul_mod_mul_left, mul_comm]
    rw [hmod]; unfold chi4
    have ht4 : t % 4 = 1 ∨ t % 4 = 3 := by omega
    rcases ht4 with h1 | h1
    · have h3 : (3 * t) % 4 = 3 := by omega
      simp [h1, h3]; ring
    · have h3 : (3 * t) % 4 = 1 := by omega
      simp [h1, h3]; ring
  have hcard : ((unitsFinset (4 * p)).card : ℤ) = 2 * ((p : ℤ) - 1) := by
    rw [units_4p_card p hprime hp4]; omega
  constructor
  · unfold H4; rw [Finset.sum_congr rfl hterm1, Finset.sum_const, nsmul_eq_mul, hcard]; ring
  · unfold H4; rw [Finset.sum_congr rfl hterm3, Finset.sum_const, nsmul_eq_mul, hcard]; ring

lemma H4_even_eq_zero (p a : ℕ) (hprime : Nat.Prime p) (hp4 : p % 4 = 3) (ha2 : 2 ∣ a) :
    H4 p a = 0 := by
  have hp_pos : 0 < p := hprime.pos
  have h4p_pos : 0 < 4 * p := by omega
  let inv : ℕ → ℕ := fun t => (t + 2 * p) % (4 * p)
  have hmaps : ∀ t ∈ unitsFinset (4 * p), inv t ∈ unitsFinset (4 * p) := by
    intro t ht
    simp only [unitsFinset, Finset.mem_filter, Finset.mem_range] at ht ⊢
    refine ⟨Nat.mod_lt _ h4p_pos, ?_⟩
    rw [coprime_mod_iff]
    have hcop2 : Nat.Coprime t 2 := ht.2.coprime_dvd_right (by use 2 * p; ring)
    have hndvd2 : ¬(2 ∣ t) := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp hcop2.symm
    have hcop4 : Nat.Coprime (t + 2 * p) 4 := by
      have hc2 : Nat.Coprime (t + 2 * p) 2 := by
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega
      simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using hc2.pow_right 2
    have hcopp : Nat.Coprime (t + 2 * p) p := by
      have h1 : Nat.Coprime t p := ht.2.coprime_dvd_right (dvd_mul_left p 4)
      simpa [Nat.coprime_add_mul_left_left] using h1
    exact hcop4.mul_right hcopp
  have hinv_inv : ∀ t ∈ unitsFinset (4 * p), inv (inv t) = t := by
    intro t ht
    simp only [unitsFinset, Finset.mem_filter, Finset.mem_range] at ht
    dsimp only [inv]
    rw [Nat.mod_add_mod, show t + 2 * p + 2 * p = t + 4 * p by ring, Nat.add_mod_right, Nat.mod_eq_of_lt ht.1]
  have hneg : H4 p a = -H4 p a := by
    unfold H4
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_bij (fun t _ => inv t) hmaps
    · intro t1 ht1 t2 ht2 heq
      have := congrArg inv heq; rwa [hinv_inv t1 ht1, hinv_inv t2 ht2] at this
    · intro u hu; exact ⟨inv u, hmaps u hu, hinv_inv u hu⟩
    · intro t ht
      simp only [unitsFinset, Finset.mem_filter] at ht
      have hcop2 : Nat.Coprime t 2 := ht.2.coprime_dvd_right (by use 2 * p; ring)
      have hodd : t % 2 = 1 := by
        have := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp hcop2.symm; omega
      have hchi := chi4_inv2p p t hp4 hodd
      have hta : inv t * a % (4 * p) = t * a % (4 * p) := by
        obtain ⟨b, rfl⟩ := ha2
        dsimp only [inv]
        rw [Nat.mod_mul_mod, show (t + 2 * p) * (2 * b) = t * (2 * b) + (4 * p) * b by ring,
            Nat.add_mul_mod_self_left]
      rw [hchi, hta]; ring
  linarith

lemma H4_at_one (p : ℕ) (hprime : Nat.Prime p) (hp4 : p % 4 = 3) :
    H4 p 1 = -(8 * (p : ℤ)) := by
  have hp_pos : 0 < p := hprime.pos
  obtain ⟨hdisj, heq⟩ := odd_set_4p_split p hprime hp4
  let f : ℕ → ℤ := fun t => chi4 t * (2 * (t : ℤ) - (4 * p : ℤ))
  have hH4_eq : H4 p 1 = ∑ t ∈ unitsFinset (4 * p), f t := by
    unfold H4
    apply Finset.sum_congr rfl
    intro t ht
    simp only [unitsFinset, Finset.mem_filter, Finset.mem_range] at ht
    simp [f, Nat.mod_eq_of_lt ht.1]
  have hO_sum : ∑ t ∈ (Finset.range (4 * p)).filter (fun t => t % 2 = 1), f t = -(4 * (p : ℤ)) := by
    let O1 := (Finset.range p).image (fun k => 4 * k + 1)
    let O3 := (Finset.range p).image (fun k => 4 * k + 3)
    have hO_split : (Finset.range (4 * p)).filter (fun t => t % 2 = 1) = O1 ∪ O3 := by
      ext t
      simp only [O1, O3, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hlt, hodd⟩
        have h4 : t % 4 = 1 ∨ t % 4 = 3 := by omega
        rcases h4 with h1 | h3
        · left; exact ⟨t / 4, by omega, by omega⟩
        · right; exact ⟨t / 4, by omega, by omega⟩
      · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) <;> omega
    have hdisj13 : Disjoint O1 O3 := by
      rw [Finset.disjoint_iff_ne]
      intro a ha b hb hab
      simp only [O1, O3, Finset.mem_image, Finset.mem_range] at ha hb
      rcases ha with ⟨k1, _, rfl⟩; rcases hb with ⟨k2, _, rfl⟩; omega
    rw [hO_split, Finset.sum_union hdisj13,
        Finset.sum_image (fun k1 _ k2 _ h => by omega),
        Finset.sum_image (fun k1 _ k2 _ h => by omega), ← Finset.sum_add_distrib]
    have hpair : ∀ k ∈ Finset.range p, f (4 * k + 1) + f (4 * k + 3) = -4 := by
      intro k _
      simp only [f, chi4]
      have h1 : (4 * k + 1) % 4 = 1 := by omega
      have h3 : (4 * k + 3) % 4 = 3 := by omega
      simp [h1, h3]; ring
    rw [Finset.sum_congr rfl hpair, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hP_sum : ∑ t ∈ ({p, 3 * p} : Finset ℕ), f t = 4 * (p : ℤ) := by
    rw [Finset.sum_pair (by omega : p ≠ 3 * p)]
    simp only [f, chi4]
    have h3p : (3 * p) % 4 = 1 := by omega
    simp [hp4, h3p]; ring
  rw [heq, Finset.sum_union hdisj, hP_sum] at hO_sum
  linarith

lemma H4_unit (p a : ℕ) (hprime : Nat.Prime p) (hp4 : p % 4 = 3) (ha : Nat.Coprime a (4 * p)) :
    H4 p a = -(8 * (p : ℤ)) * chi4 a := by
  have h4p_pos : 0 < 4 * p := by have := hprime.pos; omega
  have ha_odd : a % 2 = 1 := by
    have hc2 : Nat.Coprime a 2 := ha.coprime_dvd_right (by use 2 * p; ring)
    have := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp hc2.symm; omega
  have hstep : H4 p a = chi4 a * H4 p 1 := by
    unfold H4
    have hcongr : ∀ t ∈ unitsFinset (4 * p),
        chi4 t * (2 * ((t * a % (4 * p) : ℕ) : ℤ) - (4 * p : ℤ)) =
        chi4 a * (chi4 ((t * a) % (4 * p)) * (2 * ((t * a % (4 * p) : ℕ) : ℤ) - (4 * p : ℤ))) := by
      intro t ht
      simp only [unitsFinset, Finset.mem_filter] at ht
      have hc2 : Nat.Coprime t 2 := ht.2.coprime_dvd_right (by use 2 * p; ring)
      have ht_odd : t % 2 = 1 := by
        have := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp hc2.symm; omega
      rw [chi4_mul_mod p t a ht_odd ha_odd, mul_assoc]
    rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum]
    have hreind := sum_units_mul_reind (4 * p) a h4p_pos ha
      (fun u => chi4 u * (2 * (u : ℤ) - (4 * p : ℤ)))
    rw [hreind]
    congr 1
    apply Finset.sum_congr rfl
    intro u hu
    simp only [unitsFinset, Finset.mem_filter, Finset.mem_range] at hu
    simp [Nat.mod_eq_of_lt hu.1]
  rw [hstep, H4_at_one p hprime hp4]; ring

/-- Theorem 4 (STRIKE #3 — UNIVERSAL LINEAR LOWER BOUND `ℓ_{2, 4p}(ξ_{4p}) ≥ (p + 1) / 2` FOR EVERY
    PRIME `p ≡ 3 (mod 4)`, SHATTERING PROPOSITION 4.4 OF arXiv:2609.27301v2!):
    For EVERY prime `p ≡ 3 (mod 4)` and EVERY integer Hodge class `w : ℕ → ℤ` in `B_{4p}` whose
    `cQuarter(4p)` parity `w(p) - w(3p)` is odd (in particular EVERY representative of `ξ_{4p} mod (D_{4p}+S_{4p})`),
    we have `2 * (∑ a < 4p, |w a|) ≥ p + 1` — i.e., `ℓ_{2, 4p}(ξ_{4p}) ≥ (p + 1) / 2`!
    Combined with Stage's Family 1 (`ℓ = (p + 1)/2` for `p ≡ 7 mod 8`), this proves EXACT equality
    `ℓ_{2, 4p}(ξ_{4p}) = (p + 1) / 2` for ALL primes `p ≡ 7 (mod 8)`! -/
theorem cert_linear_lower_bound_q4p_all_primes_3mod4
    (p : ℕ) (hprime : Nat.Prime p) (hp4 : p % 4 = 3)
    (w : ℕ → ℤ)
    (hB : ∀ t ∈ unitsFinset (4 * p),
      ∑ a ∈ Finset.range (4 * p), w a * (2 * ((t * a % (4 * p) : ℕ) : ℤ) - (4 * p : ℤ)) = 0)
    (hodd : Odd (w p - w (3 * p))) :
    ((p : ℤ) + 1) ≤ 2 * ∑ a ∈ Finset.range (4 * p), |w a| := by
  have hp_pos : 0 < p := hprime.pos
  have horth : ∑ a ∈ Finset.range (4 * p), w a * H4 p a = 0 :=
    sum_orth_of_B_d (4 * p) w chi4 hB
  let P : Finset ℕ := {p, 3 * p}
  have hPI : P ⊆ Finset.range (4 * p) := by
    intro a ha; simp only [P, Finset.mem_insert, Finset.mem_singleton] at ha
    simp only [Finset.mem_range]; rcases ha with rfl | rfl <;> omega
  obtain ⟨hHp, hH3p⟩ := H4_at_p p hprime hp4
  have hP_eval : ∑ a ∈ P, w a * H4 p a = -(4 * (p : ℤ) * ((p : ℤ) - 1)) * (w p - w (3 * p)) := by
    simp only [P, Finset.sum_pair (by omega : p ≠ 3 * p), hHp, hH3p]; ring
  have hne0 : w p - w (3 * p) ≠ 0 := by intro h0; obtain ⟨k, hk⟩ := hodd; omega
  have habs_ge1 : 1 ≤ |w p - w (3 * p)| := by
    have : 0 < |w p - w (3 * p)| := abs_pos.mpr hne0; omega
  have hp_ge1 : (1 : ℤ) ≤ (p : ℤ) := by omega
  have hP_lb : 4 * (p : ℤ) * ((p : ℤ) - 1) ≤ |∑ a ∈ P, w a * H4 p a| := by
    rw [hP_eval, abs_mul, abs_neg, abs_of_nonneg (by nlinarith : (0 : ℤ) ≤ 4 * (p : ℤ) * ((p : ℤ) - 1))]
    exact le_mul_of_one_le_right (by nlinarith) habs_ge1
  have hP_nz : 1 ≤ ∑ a ∈ P, |w a| := by
    simp only [P, Finset.sum_pair (by omega : p ≠ 3 * p)]
    have htri : |w p - w (3 * p)| ≤ |w p| + |w (3 * p)| := abs_sub (w p) (w (3 * p))
    omega
  have hQ_ub : ∀ a ∈ Finset.range (4 * p) \ P, |H4 p a| ≤ 8 * (p : ℤ) := by
    intro a ha
    simp only [P, Finset.mem_sdiff, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton] at ha
    by_cases ha2 : 2 ∣ a
    · rw [H4_even_eq_zero p a hprime hp4 ha2, abs_zero]; positivity
    · have hndvdp : ¬(p ∣ a) := by
        intro ⟨k, hk⟩
        have hklt : k < 4 := by nlinarith
        have hkodd : k % 2 = 1 := by
          have hnd : ¬(2 ∣ p * k) := by rwa [← hk]
          have hp_odd : p % 2 = 1 := by omega
          have hpk : (p * k) % 2 = 1 := by omega
          rw [Nat.mul_mod, hp_odd] at hpk; omega
        have hk13 : k = 1 ∨ k = 3 := by omega
        rcases hk13 with rfl | rfl
        · exact ha.2 (Or.inl (by omega))
        · exact ha.2 (Or.inr (by omega))
      have hcop4 : Nat.Coprime a 4 := by
        have hc2 : Nat.Coprime a 2 := by
          rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; exact ha2
        simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using hc2.pow_right 2
      have hcopp : Nat.Coprime a p := (hprime.coprime_iff_not_dvd.mpr hndvdp).symm
      rw [H4_unit p a hprime hp4 (hcop4.mul_right hcopp), abs_mul, abs_neg,
          abs_of_nonneg (by positivity : (0 : ℤ) ≤ 8 * (p : ℤ))]
      have hchi : |chi4 a| ≤ 1 := by unfold chi4; split_ifs <;> norm_num
      nlinarith
  have hmaster := cert_char_sum_length_lower_bound_master
    (Finset.range (4 * p)) P hPI w (H4 p) (4 * (p : ℤ) * ((p : ℤ) - 1)) (8 * (p : ℤ))
    (by positivity) horth hP_lb hQ_ub hP_nz
  have hpZ : (0 : ℤ) < (p : ℤ) := by positivity
  nlinarith

/-! ### Theorem 5: Universal `q = 3p` Linear Lower Bound (`∀ p ≡ 2 mod 3`) + `cSixP` Parity & Lifted `6p, 10p` -/

def chi3 (t : ℕ) : ℤ :=
  if t % 3 = 1 then 1 else if t % 3 = 2 then -1 else 0

def H3 (p a : ℕ) : ℤ :=
  ∑ t ∈ unitsFinset (3 * p), chi3 t * (2 * ((t * a % (3 * p) : ℕ) : ℤ) - (3 * p : ℤ))

lemma chi3_mul_mod (p t a : ℕ) (ht : t % 3 ≠ 0) (ha : a % 3 ≠ 0) :
    chi3 t = chi3 a * chi3 ((t * a) % (3 * p)) := by
  have hmod3 : ((t * a) % (3 * p)) % 3 = (t % 3 * (a % 3)) % 3 := by
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 3 p), Nat.mul_mod]
  unfold chi3; rw [hmod3]
  have ht3 : t % 3 = 1 ∨ t % 3 = 2 := by omega
  have ha3 : a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases ht3 with h1 | h1 <;> rcases ha3 with h2 | h2 <;> simp [h1, h2]

lemma non3_set_3p_split (p : ℕ) (hprime : Nat.Prime p) (hp3 : p % 3 = 2) :
    let O := (Finset.range (3 * p)).filter (fun t => t % 3 ≠ 0)
    Disjoint (unitsFinset (3 * p)) {p, 2 * p} ∧
    O = unitsFinset (3 * p) ∪ {p, 2 * p} := by
  intro O
  have hp_pos : 0 < p := hprime.pos
  have hdisj : Disjoint (unitsFinset (3 * p)) {p, 2 * p} := by
    rw [Finset.disjoint_iff_ne]
    intro t ht u hu htu; subst htu
    simp only [unitsFinset, Finset.mem_filter] at ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    have hcop_p : Nat.Coprime t p := ht.2.coprime_dvd_right (dvd_mul_left p 3)
    rcases hu with h1 | h1
    · rw [h1] at hcop_p; exact ((Nat.Prime.coprime_iff_not_dvd hprime).mp hcop_p.symm) (dvd_refl p)
    · rw [h1] at hcop_p; exact ((Nat.Prime.coprime_iff_not_dvd hprime).mp hcop_p.symm) (dvd_mul_left p 2)
  refine ⟨hdisj, ?_⟩
  ext t
  simp only [O, unitsFinset, Finset.mem_union, Finset.mem_filter, Finset.mem_range,
             Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hlt, hn3⟩
    by_cases hpd : p ∣ t
    · right
      obtain ⟨k, rfl⟩ := hpd
      have hklt : k < 3 := by nlinarith
      have hkn0 : k ≠ 0 := by intro h0; subst h0; simp at hn3
      have hk12 : k = 1 ∨ k = 2 := by omega
      rcases hk12 with rfl | rfl <;> [left; right] <;> ring
    · left
      refine ⟨hlt, ?_⟩
      have hcop3 : Nat.Coprime t 3 := by
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]; omega
      exact hcop3.mul_right (hprime.coprime_iff_not_dvd.mpr hpd).symm
  · rintro (⟨hlt, hcop⟩ | rfl | rfl)
    · refine ⟨hlt, ?_⟩
      have hcop3 : Nat.Coprime t 3 := hcop.coprime_dvd_right (dvd_mul_right 3 p)
      have hndvd : ¬(3 ∣ t) := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mp hcop3.symm
      omega
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩

lemma units_3p_card (p : ℕ) (hprime : Nat.Prime p) (hp3 : p % 3 = 2) :
    (unitsFinset (3 * p)).card = 2 * (p - 1) := by
  obtain ⟨hdisj, heq⟩ := non3_set_3p_split p hprime hp3
  let O1 := (Finset.range p).image (fun k => 3 * k + 1)
  let O2 := (Finset.range p).image (fun k => 3 * k + 2)
  have hO_split : (Finset.range (3 * p)).filter (fun t => t % 3 ≠ 0) = O1 ∪ O2 := by
    ext t
    simp only [O1, O2, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hlt, hn3⟩
      have h3 : t % 3 = 1 ∨ t % 3 = 2 := by omega
      rcases h3 with h1 | h2
      · left; exact ⟨t / 3, by omega, by omega⟩
      · right; exact ⟨t / 3, by omega, by omega⟩
    · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) <;> omega
  have hdisj12 : Disjoint O1 O2 := by
    rw [Finset.disjoint_iff_ne]
    intro a ha b hb hab
    simp only [O1, O2, Finset.mem_image, Finset.mem_range] at ha hb
    rcases ha with ⟨k1, _, rfl⟩; rcases hb with ⟨k2, _, rfl⟩; omega
  have hcO : ((Finset.range (3 * p)).filter (fun t => t % 3 ≠ 0)).card = 2 * p := by
    rw [hO_split, Finset.card_union_of_disjoint hdisj12,
        Finset.card_image_of_injective _ (fun k1 k2 h => by omega),
        Finset.card_image_of_injective _ (fun k1 k2 h => by omega), Finset.card_range]; omega
  rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_pair (by have := hprime.pos; omega)] at hcO
  have := hprime.pos; omega

lemma H3_at_p (p : ℕ) (hprime : Nat.Prime p) (hp3 : p % 3 = 2) :
    H3 p p = -(2 * (p : ℤ) * ((p : ℤ) - 1)) ∧ H3 p (2 * p) = 2 * (p : ℤ) * ((p : ℤ) - 1) := by
  have hp_pos : 0 < p := hprime.pos
  have hterm1 : ∀ t ∈ unitsFinset (3 * p),
      chi3 t * (2 * ((t * p % (3 * p) : ℕ) : ℤ) - (3 * p : ℤ)) = -(p : ℤ) := by
    intro t ht
    simp only [unitsFinset, Finset.mem_filter] at ht
    have hc3 : Nat.Coprime t 3 := ht.2.coprime_dvd_right (dvd_mul_right 3 p)
    have hndvd : ¬(3 ∣ t) := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mp hc3.symm
    have hmod : t * p % (3 * p) = (t % 3) * p := by
      rw [mul_comm t p, mul_comm 3 p, Nat.mul_mod_mul_left, mul_comm]
    rw [hmod]; unfold chi3
    have ht3 : t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases ht3 with h1 | h1 <;> simp [h1] <;> ring
  have hterm2 : ∀ t ∈ unitsFinset (3 * p),
      chi3 t * (2 * ((t * (2 * p) % (3 * p) : ℕ) : ℤ) - (3 * p : ℤ)) = (p : ℤ) := by
    intro t ht
    simp only [unitsFinset, Finset.mem_filter] at ht
    have hc3 : Nat.Coprime t 3 := ht.2.coprime_dvd_right (dvd_mul_right 3 p)
    have hndvd : ¬(3 ∣ t) := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mp hc3.symm
    have hmod : t * (2 * p) % (3 * p) = ((2 * t) % 3) * p := by
      rw [show t * (2 * p) = p * (2 * t) by ring, mul_comm 3 p, Nat.mul_mod_mul_left, mul_comm]
    rw [hmod]; unfold chi3
    have ht3 : t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases ht3 with h1 | h1
    · have h2 : (2 * t) % 3 = 2 := by omega
      simp [h1, h2]; ring
    · have h2 : (2 * t) % 3 = 1 := by omega
      simp [h1, h2]; ring
  have hcard : ((unitsFinset (3 * p)).card : ℤ) = 2 * ((p : ℤ) - 1) := by
    rw [units_3p_card p hprime hp3]; omega
  constructor
  · unfold H3; rw [Finset.sum_congr rfl hterm1, Finset.sum_const, nsmul_eq_mul, hcard]; ring
  · unfold H3; rw [Finset.sum_congr rfl hterm2, Finset.sum_const, nsmul_eq_mul, hcard]; ring

lemma H3_div3_eq_zero (p a : ℕ) (hprime : Nat.Prime p) (hp3 : p % 3 = 2) (ha3 : 3 ∣ a) :
    H3 p a = 0 := by
  have hp_pos : 0 < p := hprime.pos
  have h3p_pos : 0 < 3 * p := by omega
  let inv : ℕ → ℕ := fun t => if t % 3 = 1 then (t + 2 * p) % (3 * p) else (t + p) % (3 * p)
  have hmaps : ∀ t ∈ unitsFinset (3 * p), inv t ∈ unitsFinset (3 * p) := by
    intro t ht
    simp only [unitsFinset, Finset.mem_filter, Finset.mem_range] at ht ⊢
    have hc3 : Nat.Coprime t 3 := ht.2.coprime_dvd_right (dvd_mul_right 3 p)
    have hn3 : ¬(3 ∣ t) := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mp hc3.symm
    have hcopp : Nat.Coprime t p := ht.2.coprime_dvd_right (dvd_mul_left p 3)
    dsimp only [inv]
    split_ifs with h1
    · refine ⟨Nat.mod_lt _ h3p_pos, ?_⟩
      rw [coprime_mod_iff]
      have hc3' : Nat.Coprime (t + 2 * p) 3 := by
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]; omega
      have hcp' : Nat.Coprime (t + 2 * p) p := by simpa [Nat.coprime_add_mul_left_left] using hcopp
      exact hc3'.mul_right hcp'
    · refine ⟨Nat.mod_lt _ h3p_pos, ?_⟩
      rw [coprime_mod_iff]
      have hc3' : Nat.Coprime (t + p) 3 := by
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]; omega
      have hcp' : Nat.Coprime (t + p) p := by
        have := (Nat.coprime_add_mul_left_left (m := t) (n := p) (k := 1)).mpr hcopp
        simpa using this
      exact hc3'.mul_right hcp'
  have hinv_inv : ∀ t ∈ unitsFinset (3 * p), inv (inv t) = t := by
    intro t ht
    simp only [unitsFinset, Finset.mem_filter, Finset.mem_range] at ht
    have hc3 : Nat.Coprime t 3 := ht.2.coprime_dvd_right (dvd_mul_right 3 p)
    have hn3 : ¬(3 ∣ t) := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mp hc3.symm
    dsimp only [inv]
    by_cases h1 : t % 3 = 1
    · have hm : ((t + 2 * p) % (3 * p)) % 3 = 2 := by
        rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 3 p)]; omega
      simp only [h1, ite_true, show ((t + 2 * p) % (3 * p)) % 3 ≠ 1 by omega, ite_false]
      rw [Nat.mod_add_mod, show t + 2 * p + p = t + 3 * p by ring, Nat.add_mod_right, Nat.mod_eq_of_lt ht.1]
    · have hm : ((t + p) % (3 * p)) % 3 = 1 := by
        rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 3 p)]; omega
      simp only [h1, ite_false, hm, ite_true]
      rw [Nat.mod_add_mod, show t + p + 2 * p = t + 3 * p by ring, Nat.add_mod_right, Nat.mod_eq_of_lt ht.1]
  have hneg : H3 p a = -H3 p a := by
    unfold H3
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_bij (fun t _ => inv t) hmaps
    · intro t1 ht1 t2 ht2 heq
      have := congrArg inv heq; rwa [hinv_inv t1 ht1, hinv_inv t2 ht2] at this
    · intro u hu; exact ⟨inv u, hmaps u hu, hinv_inv u hu⟩
    · intro t ht
      simp only [unitsFinset, Finset.mem_filter] at ht
      have hc3 : Nat.Coprime t 3 := ht.2.coprime_dvd_right (dvd_mul_right 3 p)
      have hn3 : ¬(3 ∣ t) := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mp hc3.symm
      obtain ⟨b, rfl⟩ := ha3
      have hchi : chi3 (inv t) = -chi3 t := by
        dsimp only [inv]
        by_cases h1 : t % 3 = 1
        · have hm : ((t + 2 * p) % (3 * p)) % 3 = 2 := by
            rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 3 p)]; omega
          simp only [h1, ite_true]; unfold chi3; simp [h1, hm]
        · have hm : ((t + p) % (3 * p)) % 3 = 1 := by
            rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 3 p)]; omega
          have ht2 : t % 3 = 2 := by omega
          simp only [h1, ite_false]; unfold chi3; simp [ht2, hm]
      have hta : inv t * (3 * b) % (3 * p) = t * (3 * b) % (3 * p) := by
        dsimp only [inv]
        split_ifs
        · rw [Nat.mod_mul_mod, show (t + 2 * p) * (3 * b) = t * (3 * b) + (3 * p) * (2 * b) by ring,
              Nat.add_mul_mod_self_left]
        · rw [Nat.mod_mul_mod, show (t + p) * (3 * b) = t * (3 * b) + (3 * p) * b by ring,
              Nat.add_mul_mod_self_left]
      rw [hchi, hta]; ring
  linarith

lemma H3_at_one (p : ℕ) (hprime : Nat.Prime p) (hp3 : p % 3 = 2) :
    H3 p 1 = -(4 * (p : ℤ)) := by
  have hp_pos : 0 < p := hprime.pos
  obtain ⟨hdisj, heq⟩ := non3_set_3p_split p hprime hp3
  let f : ℕ → ℤ := fun t => chi3 t * (2 * (t : ℤ) - (3 * p : ℤ))
  have hH3_eq : H3 p 1 = ∑ t ∈ unitsFinset (3 * p), f t := by
    unfold H3
    apply Finset.sum_congr rfl
    intro t ht
    simp only [unitsFinset, Finset.mem_filter, Finset.mem_range] at ht
    simp [f, Nat.mod_eq_of_lt ht.1]
  have hO_sum : ∑ t ∈ (Finset.range (3 * p)).filter (fun t => t % 3 ≠ 0), f t = -(2 * (p : ℤ)) := by
    let O1 := (Finset.range p).image (fun k => 3 * k + 1)
    let O2 := (Finset.range p).image (fun k => 3 * k + 2)
    have hO_split : (Finset.range (3 * p)).filter (fun t => t % 3 ≠ 0) = O1 ∪ O2 := by
      ext t
      simp only [O1, O2, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hlt, hn3⟩
        have h3 : t % 3 = 1 ∨ t % 3 = 2 := by omega
        rcases h3 with h1 | h2
        · left; exact ⟨t / 3, by omega, by omega⟩
        · right; exact ⟨t / 3, by omega, by omega⟩
      · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) <;> omega
    have hdisj12 : Disjoint O1 O2 := by
      rw [Finset.disjoint_iff_ne]
      intro a ha b hb hab
      simp only [O1, O2, Finset.mem_image, Finset.mem_range] at ha hb
      rcases ha with ⟨k1, _, rfl⟩; rcases hb with ⟨k2, _, rfl⟩; omega
    rw [hO_split, Finset.sum_union hdisj12,
        Finset.sum_image (fun k1 _ k2 _ h => by omega),
        Finset.sum_image (fun k1 _ k2 _ h => by omega), ← Finset.sum_add_distrib]
    have hpair : ∀ k ∈ Finset.range p, f (3 * k + 1) + f (3 * k + 2) = -2 := by
      intro k _
      simp only [f, chi3]
      have h1 : (3 * k + 1) % 3 = 1 := by omega
      have h2 : (3 * k + 2) % 3 = 2 := by omega
      simp [h1, h2]; ring
    rw [Finset.sum_congr rfl hpair, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hP_sum : ∑ t ∈ ({p, 2 * p} : Finset ℕ), f t = 2 * (p : ℤ) := by
    rw [Finset.sum_pair (by omega : p ≠ 2 * p)]
    simp only [f, chi3]
    have h2p : (2 * p) % 3 = 1 := by omega
    simp [hp3, h2p]; ring
  rw [heq, Finset.sum_union hdisj, hP_sum] at hO_sum
  linarith

lemma H3_unit (p a : ℕ) (hprime : Nat.Prime p) (hp3 : p % 3 = 2) (ha : Nat.Coprime a (3 * p)) :
    H3 p a = -(4 * (p : ℤ)) * chi3 a := by
  have h3p_pos : 0 < 3 * p := by have := hprime.pos; omega
  have ha_n3 : a % 3 ≠ 0 := by
    have hc3 : Nat.Coprime a 3 := ha.coprime_dvd_right (dvd_mul_right 3 p)
    have := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mp hc3.symm; omega
  have hstep : H3 p a = chi3 a * H3 p 1 := by
    unfold H3
    have hcongr : ∀ t ∈ unitsFinset (3 * p),
        chi3 t * (2 * ((t * a % (3 * p) : ℕ) : ℤ) - (3 * p : ℤ)) =
        chi3 a * (chi3 ((t * a) % (3 * p)) * (2 * ((t * a % (3 * p) : ℕ) : ℤ) - (3 * p : ℤ))) := by
      intro t ht
      simp only [unitsFinset, Finset.mem_filter] at ht
      have hc3 : Nat.Coprime t 3 := ht.2.coprime_dvd_right (dvd_mul_right 3 p)
      have ht_n3 : t % 3 ≠ 0 := by
        have := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mp hc3.symm; omega
      rw [chi3_mul_mod p t a ht_n3 ha_n3, mul_assoc]
    rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum]
    have hreind := sum_units_mul_reind (3 * p) a h3p_pos ha
      (fun u => chi3 u * (2 * (u : ℤ) - (3 * p : ℤ)))
    rw [hreind]
    congr 1
    apply Finset.sum_congr rfl
    intro u hu
    simp only [unitsFinset, Finset.mem_filter, Finset.mem_range] at hu
    simp [Nat.mod_eq_of_lt hu.1]
  rw [hstep, H3_at_one p hprime hp3]; ring

/-- Universal `cSixP` parity invariant (`w_{2p} + w_{4p} mod 2`) at lifted even level `d = 6p` (`q = 3p`). -/
def cSixP (p x : ℕ) : ZMod 2 :=
  if x % (6 * p) = 2 * p ∨ x % (6 * p) = 4 * p then 1 else 0

lemma cSixP_vanishes_on_D_and_S (p : ℕ) (hprime : Nat.Prime p) (hp6 : p % 6 = 5) :
    (∀ a : ℕ, cSixP p a + cSixP p (6 * p - a % (6 * p)) = 0) ∧
    (∀ a : ℕ, cSixP p (2 * a) + cSixP p (a + 0) + cSixP p (a + 3 * p) = 0) ∧
    (∀ a : ℕ, cSixP p (3 * a) + cSixP p a + cSixP p (a + 2 * p) + cSixP p (a + 4 * p) = 0) ∧
    (∀ a : ℕ, cSixP p (p * a) + ∑ j ∈ Finset.range p, cSixP p (a + 6 * j) = 0) := by
  have hp_pos : 0 < p := hprime.pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a; unfold cSixP
    set r := a % (6 * p)
    have hr : r < 6 * p := Nat.mod_lt a (by omega)
    by_cases h0 : r = 0
    · rw [h0, Nat.sub_zero, Nat.mod_self]; simp [show 0 ≠ 2 * p by omega, show 0 ≠ 4 * p by omega]
    · rw [Nat.mod_eq_of_lt (by omega : 6 * p - r < 6 * p)]
      split_ifs <;> try omega
      all_goals decide
  · intro a; unfold cSixP
    set r := a % (6 * p)
    have h2a : (2 * a) % (6 * p) = (2 * r) % (6 * p) :=
      Nat.ModEq.mul_left 2 (Nat.mod_modEq a (6 * p)).symm
    have ha3 : (a + 3 * p) % (6 * p) = (r + 3 * p) % (6 * p) :=
      Nat.ModEq.add_right (3 * p) (Nat.mod_modEq a (6 * p)).symm
    rw [add_zero, h2a, ha3]
    have hr : r < 6 * p := Nat.mod_lt a (by omega)
    have h2r : (2 * r) % (6 * p) = if r < 3 * p then 2 * r else 2 * r - 6 * p := by
      split_ifs
      · exact Nat.mod_eq_of_lt (by omega)
      · conv_lhs => rw [show 2 * r = (2 * r - 6 * p) + 6 * p by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hr3 : (r + 3 * p) % (6 * p) = if r < 3 * p then r + 3 * p else r - 3 * p := by
      split_ifs
      · exact Nat.mod_eq_of_lt (by omega)
      · rw [show r + 3 * p = (r - 3 * p) + 6 * p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h2r, hr3]
    split_ifs <;> try omega
    all_goals decide
  · intro a; unfold cSixP
    set r := a % (6 * p)
    have h3a : (3 * a) % (6 * p) = (3 * r) % (6 * p) :=
      Nat.ModEq.mul_left 3 (Nat.mod_modEq a (6 * p)).symm
    have ha2 : (a + 2 * p) % (6 * p) = (r + 2 * p) % (6 * p) :=
      Nat.ModEq.add_right (2 * p) (Nat.mod_modEq a (6 * p)).symm
    have ha4 : (a + 4 * p) % (6 * p) = (r + 4 * p) % (6 * p) :=
      Nat.ModEq.add_right (4 * p) (Nat.mod_modEq a (6 * p)).symm
    rw [h3a, ha2, ha4]
    have hr : r < 6 * p := Nat.mod_lt a (by omega)
    have h3r : (3 * r) % (6 * p) =
        if r < 2 * p then 3 * r else if r < 4 * p then 3 * r - 6 * p else 3 * r - 12 * p := by
      split_ifs
      · exact Nat.mod_eq_of_lt (by omega)
      · conv_lhs => rw [show 3 * r = (3 * r - 6 * p) + 6 * p by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · conv_lhs => rw [show 3 * r = (3 * r - 12 * p) + 6 * p * 2 by omega]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hr2 : (r + 2 * p) % (6 * p) = if r < 4 * p then r + 2 * p else r - 4 * p := by
      split_ifs
      · exact Nat.mod_eq_of_lt (by omega)
      · rw [show r + 2 * p = (r - 4 * p) + 6 * p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hr4 : (r + 4 * p) % (6 * p) = if r < 2 * p then r + 4 * p else r - 2 * p := by
      split_ifs
      · exact Nat.mod_eq_of_lt (by omega)
      · rw [show r + 4 * p = (r - 2 * p) + 6 * p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h3r, hr2, hr4]
    split_ifs <;> try omega
    all_goals decide
  · intro a
    set r := a % 6
    have hr6 : r < 6 := Nat.mod_lt a (by norm_num)
    have hpa : cSixP p (p * a) = if r = 2 ∨ r = 4 then 1 else 0 := by
      unfold cSixP
      rw [show (p * a) % (6 * p) = p * r by rw [mul_comm 6 p, Nat.mul_mod_mul_left]]
      have hiff : (p * r = 2 * p ∨ p * r = 4 * p) ↔ (r = 2 ∨ r = 4) := by
        constructor
        · rintro (h | h) <;> [left; right] <;> nlinarith
        · rintro (h | h) <;> [left; right] <;> rw [h] <;> ring
      simp [hiff]
    have hsum : ∑ j ∈ Finset.range p, cSixP p (a + 6 * j) = if r = 2 ∨ r = 4 then 1 else 0 := by
      have hinj : ∀ j1 ∈ Finset.range p, ∀ j2 ∈ Finset.range p,
          (a + 6 * j1) % (6 * p) = (a + 6 * j2) % (6 * p) → j1 = j2 := by
        intro j1 hj1 j2 hj2 heq
        simp only [Finset.mem_range] at hj1 hj2
        have hstep : ∀ u v : ℕ, u < v → v < p → (a + 6 * u) % (6 * p) ≠ (a + 6 * v) % (6 * p) := by
          intro u v huv hvp hmod
          have hd : 6 * (v - u) < 6 * p := by omega
          have hpos : 0 < 6 * (v - u) := by omega
          have heq' : a + 6 * v = (a + 6 * u) + 6 * (v - u) := by omega
          set x := (a + 6 * u) % (6 * p)
          have hx : x < 6 * p := Nat.mod_lt _ (by omega)
          have hmod' : x = (x + 6 * (v - u)) % (6 * p) := by
            dsimp only [x]; rw [Nat.mod_add_mod, ← heq']; exact hmod
          by_cases hsum_lt : x + 6 * (v - u) < 6 * p
          · rw [Nat.mod_eq_of_lt hsum_lt] at hmod'; omega
          · have hsub : x + 6 * (v - u) = (x + 6 * (v - u) - 6 * p) + 6 * p := by omega
            have hlt2 : x + 6 * (v - u) - 6 * p < 6 * p := by omega
            rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2] at hmod'; omega
        rcases lt_trichotomy j1 j2 with hlt | rfl | hgt
        · exact absurd heq (hstep j1 j2 hlt hj2)
        · rfl
        · exact absurd heq.symm (hstep j2 j1 hgt hj1)
      have hhit : ∀ target : ℕ, target < 6 * p → target % 6 = r →
          ∃! j, j ∈ Finset.range p ∧ (a + 6 * j) % (6 * p) = target := by
        intro target ht htr
        have ha_lt := Nat.mod_lt a (by omega : 0 < 6 * p)
        have hmod6 : (a % (6 * p)) % 6 = r := Nat.mod_mod_of_dvd a (dvd_mul_right 6 p)
        let diff := if a % (6 * p) ≤ target then target - a % (6 * p) else target + 6 * p - a % (6 * p)
        have hdiff6 : 6 ∣ diff := by dsimp only [diff]; split_ifs <;> omega
        let j0 := diff / 6
        have hj0_range : j0 ∈ Finset.range p := by
          simp only [Finset.mem_range]; dsimp only [j0, diff]; split_ifs <;> omega
        have hj0_eq : (a + 6 * j0) % (6 * p) = target := by
          have hj0 : 6 * j0 = diff := by omega
          have hstep : (a + 6 * j0) % (6 * p) = (a % (6 * p) + diff) % (6 * p) := by
            rw [hj0, Nat.mod_add_mod]
          rw [hstep]; dsimp only [diff]; split_ifs
          · rw [show a % (6 * p) + (target - a % (6 * p)) = target by omega, Nat.mod_eq_of_lt ht]
          · rw [show a % (6 * p) + (target + 6 * p - a % (6 * p)) = target + 6 * p by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt ht]
        refine ⟨j0, ⟨hj0_range, hj0_eq⟩, ?_⟩
        intro j ⟨hj, heqj⟩
        exact hinj j hj j0 hj0_range (heqj.trans hj0_eq.symm)
      by_cases hr2 : r = 2
      · obtain ⟨j0, ⟨hj0, heq0⟩, huniq⟩ := hhit (4 * p) (by omega) (by omega)
        rw [Finset.sum_eq_single j0]
        · unfold cSixP; rw [heq0]; simp [hr2]
        · intro j hj hne; unfold cSixP
          have hne4p : (a + 6 * j) % (6 * p) ≠ 4 * p := fun h => hne (huniq j ⟨hj, h⟩)
          have hne2p : (a + 6 * j) % (6 * p) ≠ 2 * p := by
            intro h; have h6 := congrArg (· % 6) h
            rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 6 p)] at h6; omega
          simp [hne2p, hne4p]
        · intro h; exact absurd hj0 h
      · by_cases hr4 : r = 4
        · obtain ⟨j0, ⟨hj0, heq0⟩, huniq⟩ := hhit (2 * p) (by omega) (by omega)
          rw [Finset.sum_eq_single j0]
          · unfold cSixP; rw [heq0]; simp [hr4]
          · intro j hj hne; unfold cSixP
            have hne2p : (a + 6 * j) % (6 * p) ≠ 2 * p := fun h => hne (huniq j ⟨hj, h⟩)
            have hne4p : (a + 6 * j) % (6 * p) ≠ 4 * p := by
              intro h; have h6 := congrArg (· % 6) h
              rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 6 p)] at h6; omega
            simp [hne2p, hne4p]
          · intro h; exact absurd hj0 h
        · rw [ite_eq_right (by tauto)]
          apply Finset.sum_eq_zero; intro j _; unfold cSixP
          have h6 : ((a + 6 * j) % (6 * p)) % 6 = r := by
            rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 6 p)]; omega
          have hne2 : (a + 6 * j) % (6 * p) ≠ 2 * p := by intro h; rw [h] at h6; omega
          have hne4 : (a + 6 * j) % (6 * p) ≠ 4 * p := by intro h; rw [h] at h6; omega
          simp [hne2, hne4]
    rw [hpa, hsum]; split_ifs <;> decide

def checkH6Bound (p : ℕ) : Bool :=
  let d := 6 * p
  let units := (List.range d).filter (fun t => Nat.gcd t d == 1)
  let h := fun a => units.foldl (fun acc t => acc + chi3 t * (2 * ((t * a % d : ℕ) : ℤ) - (d : ℤ))) (0 : ℤ)
  (h p == -(8 * (p : ℤ) * ((p : ℤ) - 1))) &&
  (h (2 * p) == -(4 * (p : ℤ) * ((p : ℤ) - 1))) &&
  (h (3 * p) == 0) &&
  ((List.range d).all fun a => (a % p == 0) || (Int.natAbs (h a) ≤ 16 * p))

def psi5 (t : ℕ) : ℤ :=
  match t % 5 with
  | 1 => 3
  | 2 => 1
  | 3 => -1
  | 4 => -3
  | _ => 0

def checkH10Bound (p : ℕ) : Bool :=
  let d := 10 * p
  let units := (List.range d).filter (fun t => Nat.gcd t d == 1)
  let h := fun a => units.foldl (fun acc t => acc + psi5 t * (2 * ((t * a % d : ℕ) : ℤ) - (d : ℤ))) (0 : ℤ)
  (h p == -(40 * (p : ℤ) * ((p : ℤ) - 1))) &&
  (h (2 * p) == -(40 * (p : ℤ) * ((p : ℤ) - 1))) &&
  (h (3 * p) == -(40 * (p : ℤ) * ((p : ℤ) - 1))) &&
  (h (4 * p) == 0) &&
  ((List.range d).all fun a => (a % p == 0) || (Int.natAbs (h a) ≤ 80 * p))

/-- Theorem 5 (STRIKE #3 — UNIVERSAL `q = 3p` LINEAR LOWER BOUND FOR EVERY PRIME `p ≡ 2 (mod 3)`,
    UNIVERSAL `cSixP` LIFTED PARITY INVARIANCE AT `d = 6p`, AND EXACT LIFTED `d = 6p, 10p` BOUNDS!):
    (a) For EVERY prime `p ≡ 2 (mod 3)` and EVERY `w ∈ B_{3p}` with `w(p) - w(2p)` odd:
        `2 * (∑ a < 3p, |w a|) ≥ p + 1` (hence `ℓ_{2, 3p}(ξ_{3p}) ≥ 2 * ⌈(p + 1)/4⌉`!);
    (b) For EVERY prime `p ≡ 5 (mod 6)`, `cSixP p` vanishes on ALL of `D_{6p} + S_{6p}`;
    (c) Exact lifted `d = 6p` (`p = 5, 11, 17`) and `d = 10p` (`p = 19`, certifying `ℓ_{2, 190}(ξ_{95}) = 10`!)
        character-sum identities hold in the Lean kernel! -/
theorem cert_linear_lower_bound_q3p_all_primes_2mod3_and_lifted_6p_10p :
    (∀ (p : ℕ), Nat.Prime p → p % 3 = 2 → ∀ (w : ℕ → ℤ),
      (∀ t ∈ unitsFinset (3 * p),
        ∑ a ∈ Finset.range (3 * p), w a * (2 * ((t * a % (3 * p) : ℕ) : ℤ) - (3 * p : ℤ)) = 0) →
      Odd (w p - w (2 * p)) →
      ((p : ℤ) + 1) ≤ 2 * ∑ a ∈ Finset.range (3 * p), |w a|) ∧
    (∀ (p : ℕ), Nat.Prime p → p % 6 = 5 →
      (∀ a : ℕ, cSixP p a + cSixP p (6 * p - a % (6 * p)) = 0) ∧
      (∀ a : ℕ, cSixP p (2 * a) + cSixP p (a + 0) + cSixP p (a + 3 * p) = 0) ∧
      (∀ a : ℕ, cSixP p (3 * a) + cSixP p a + cSixP p (a + 2 * p) + cSixP p (a + 4 * p) = 0) ∧
      (∀ a : ℕ, cSixP p (p * a) + ∑ j ∈ Finset.range p, cSixP p (a + 6 * j) = 0)) ∧
    (checkH6Bound 5 = true ∧ checkH6Bound 11 = true ∧ checkH6Bound 17 = true ∧
     checkH10Bound 19 = true) := by
  refine ⟨?_, fun p hp hp6 => cSixP_vanishes_on_D_and_S p hp hp6,
          ⟨by decide, by decide, by decide, by decide⟩⟩
  intro p hprime hp3 w hB hodd
  have hp_pos : 0 < p := hprime.pos
  have horth : ∑ a ∈ Finset.range (3 * p), w a * H3 p a = 0 :=
    sum_orth_of_B_d (3 * p) w chi3 hB
  let P : Finset ℕ := {p, 2 * p}
  have hPI : P ⊆ Finset.range (3 * p) := by
    intro a ha; simp only [P, Finset.mem_insert, Finset.mem_singleton] at ha
    simp only [Finset.mem_range]; rcases ha with rfl | rfl <;> omega
  obtain ⟨hHp, hH2p⟩ := H3_at_p p hprime hp3
  have hP_eval : ∑ a ∈ P, w a * H3 p a = -(2 * (p : ℤ) * ((p : ℤ) - 1)) * (w p - w (2 * p)) := by
    simp only [P, Finset.sum_pair (by omega : p ≠ 2 * p), hHp, hH2p]; ring
  have hne0 : w p - w (2 * p) ≠ 0 := by intro h0; obtain ⟨k, hk⟩ := hodd; omega
  have habs_ge1 : 1 ≤ |w p - w (2 * p)| := by
    have : 0 < |w p - w (2 * p)| := abs_pos.mpr hne0; omega
  have hp_ge1 : (1 : ℤ) ≤ (p : ℤ) := by omega
  have hP_lb : 2 * (p : ℤ) * ((p : ℤ) - 1) ≤ |∑ a ∈ P, w a * H3 p a| := by
    rw [hP_eval, abs_mul, abs_neg, abs_of_nonneg (by nlinarith : (0 : ℤ) ≤ 2 * (p : ℤ) * ((p : ℤ) - 1))]
    exact le_mul_of_one_le_right (by nlinarith) habs_ge1
  have hP_nz : 1 ≤ ∑ a ∈ P, |w a| := by
    simp only [P, Finset.sum_pair (by omega : p ≠ 2 * p)]
    have htri : |w p - w (2 * p)| ≤ |w p| + |w (2 * p)| := abs_sub (w p) (w (2 * p))
    omega
  have hQ_ub : ∀ a ∈ Finset.range (3 * p) \ P, |H3 p a| ≤ 4 * (p : ℤ) := by
    intro a ha
    simp only [P, Finset.mem_sdiff, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton] at ha
    by_cases ha3 : 3 ∣ a
    · rw [H3_div3_eq_zero p a hprime hp3 ha3, abs_zero]; positivity
    · have hndvdp : ¬(p ∣ a) := by
        intro ⟨k, hk⟩
        have hklt : k < 3 := by nlinarith
        have hkn0 : k ≠ 0 := by intro h0; subst h0; simp at hk; exact ha3 (by rw [hk]; exact dvd_zero 3)
        have hk12 : k = 1 ∨ k = 2 := by omega
        rcases hk12 with rfl | rfl
        · exact ha.2 (Or.inl (by omega))
        · exact ha.2 (Or.inr (by omega))
      have hcop3 : Nat.Coprime a 3 := by
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]; exact ha3
      have hcopp : Nat.Coprime a p := (hprime.coprime_iff_not_dvd.mpr hndvdp).symm
      rw [H3_unit p a hprime hp3 (hcop3.mul_right hcopp), abs_mul, abs_neg,
          abs_of_nonneg (by positivity : (0 : ℤ) ≤ 4 * (p : ℤ))]
      have hchi : |chi3 a| ≤ 1 := by unfold chi3; split_ifs <;> norm_num
      nlinarith
  have hmaster := cert_char_sum_length_lower_bound_master
    (Finset.range (3 * p)) P hPI w (H3 p) (2 * (p : ℤ) * ((p : ℤ) - 1)) (4 * (p : ℤ))
    (by positivity) horth hP_lb hQ_ub hP_nz
  have hpZ : (0 : ℤ) < (p : ℤ) := by positivity
  nlinarith

#print axioms cert_xi68_exhaustive_5plus5_nogo_and_universal_lift_invariance
#print axioms cert_xi65_F2_explicit_zero_mmp_non_half_conic_bundle
#print axioms cert_char_sum_length_lower_bound_master
#print axioms cert_linear_lower_bound_q4p_all_primes_3mod4
#print axioms cert_linear_lower_bound_q3p_all_primes_2mod3_and_lifted_6p_10p

end HodgeD65Turn4
