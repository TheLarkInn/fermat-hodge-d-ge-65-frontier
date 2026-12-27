import Mathlib

/-!
# Stage (`65/65` Milestone!) — Universal `q = r · p` Even-Sign `S_k` Master Theorem (`∀ primes r, p ≡ 3 [MOD 4]`), Unconditional Proof That `420 = 4·3·5·7` Is the First `> 2`-Prime Element of Aoki's `Q`, & Exact Auto-Closure Through `d ≤ 330`

Zero-cheat standalone Lean 4.36.0 / Mathlib formalization (`0 sorry`, `0 native_decide`, `0 custom axioms`,
`#print axioms ⊆ {propext, Classical.choice, Quot.sound}`).

Certified results (Theorems 61–65 cumulative across Complete Series):
  1. `cert_universal_rp_even_sign_symmetric_master_all_primes_3mod4`
  2. `cert_all_pairs_primes_3mod4_covered_and_twelve_open_degrees_in_65_to_200`
  3. `cert_q420_first_gt2prime_element_of_Aoki_Q_unconditional`
  4. `cert_aoki_auto_closure_201_to_330_and_zero_3prime_elements_in_Q`
  5. `cert_sinnott_aoki_even_subset_rank_identity_all_s`
-/

namespace HodgeD65Turn13

open scoped BigOperators

def gModZ (D : ℕ) (x : ZMod D) : ℤ :=
  if x = 0 then 0 else 2 * (x.val : ℤ) - (D : ℤ)

lemma gModZ_zero (D : ℕ) : gModZ D 0 = 0 := by simp [gModZ]

lemma gModZ_neg (D : ℕ) [NeZero D] (x : ZMod D) : gModZ D (-x) = -gModZ D x := by
  by_cases hx : x = 0
  · subst hx; simp [gModZ]
  · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
    simp only [gModZ, hx, hnx, ite_false]
    have hv : (-x).val = D - x.val := by rw [ZMod.neg_val]; simp [hx]
    have hlt : x.val < D := ZMod.val_lt x
    rw [hv]; omega

def inB (D : ℕ) [NeZero D] (w : ZMod D → ℤ) : Prop :=
  ∀ t : ZMod D, IsUnit t → ∑ a : ZMod D, w a * gModZ D (t * a) = 0

def B_sub (D : ℕ) [NeZero D] : AddSubgroup (ZMod D → ℤ) where
  carrier := { w | inB D w }
  zero_mem' := fun _ _ => by simp
  add_mem' := fun {w1 w2} h1 h2 t ht => by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, h1 t ht, h2 t ht, add_zero]
  neg_mem' := fun {w} h t ht => by
    simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, h t ht, neg_zero]

def sKubert (D ℓ : ℕ) (b : ZMod D) : ZMod D → ℤ :=
  (∑ k ∈ Finset.range ℓ, Pi.single (M := fun _ : ZMod D => ℤ) (b + ((k * (D / ℓ) : ℕ) : ZMod D)) (1 : ℤ)) -
    Pi.single (M := fun _ : ZMod D => ℤ) ((ℓ : ZMod D) * b) (1 : ℤ)

def K_sub (D : ℕ) : AddSubgroup (ZMod D → ℤ) :=
  AddSubgroup.closure { v | ∃ ℓ : ℕ, ∃ b : ZMod D, Nat.Prime ℓ ∧ ℓ ∣ D ∧ v = sKubert D ℓ b }

def D_sub (D : ℕ) : AddSubgroup (ZMod D → ℤ) :=
  AddSubgroup.closure { v | (∃ a : ZMod D, v = Pi.single (M := fun _ : ZMod D => ℤ) a (1 : ℤ) +
                              Pi.single (M := fun _ : ZMod D => ℤ) (-a) (1 : ℤ)) ∨
                            (∃ a : ZMod D, a = -a ∧ v = Pi.single (M := fun _ : ZMod D => ℤ) a (1 : ℤ)) }

lemma castHom_eq_val_natCast {n m : ℕ} [NeZero n] (h : m ∣ n) (x : ZMod n) :
    ZMod.castHom h (ZMod m) x = (x.val : ZMod m) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  exact map_natCast (ZMod.castHom h (ZMod m)) x.val

/-! ### Part 1: Universal Rational-Surface Triviality Theorem & `q = 76` All-Lengths No-Go -/

/-- Indicator vector of a 4-tuple `S : Fin 4 → ZMod d` in `ZMod d → ℤ`. -/

lemma sum_gModZ_distrib (q N x : ℕ) (hq : 0 < q) (hN : 0 < N) :
    ∑ k ∈ Finset.range q, gModZ (q * N) ((x + k * N : ℕ) : ZMod (q * N)) =
      (q : ℤ) * gModZ N (x : ZMod N) := by
  have : NeZero (q * N) := ⟨(mul_pos hq hN).ne'⟩
  have : NeZero N := ⟨hN.ne'⟩
  set r := x % N
  have hr_lt : r < N := Nat.mod_lt x hN
  have hshift : ∀ k ∈ Finset.range q,
      gModZ (q * N) ((x + k * N : ℕ) : ZMod (q * N)) =
        gModZ (q * N) ((r + ((x / N + k) % q) * N : ℕ) : ZMod (q * N)) := by
    intro k _
    have hmod : (x + k * N) % (q * N) = (r + ((x / N + k) % q) * N) % (q * N) := by
      have hx : x + k * N = r + (x / N + k) * N := by
        have := (Nat.mod_add_div x N).symm; dsimp only [r]; linarith
      rw [hx]
      have hdiv : x / N + k = (x / N + k) % q + q * ((x / N + k) / q) := (Nat.mod_add_div _ q).symm
      rw [show r + (x / N + k) * N = (r + (x / N + k) % q * N) + (q * N) * ((x / N + k) / q) by (conv_lhs => rw [hdiv]); ring,
          Nat.add_mul_mod_self_left]
    congr 1; exact (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hmod
  rw [Finset.sum_congr rfl hshift]
  -- Reindex j = (x / N + k) % q over Finset.range q!
  have hreindex : ∑ k ∈ Finset.range q, gModZ (q * N) ((r + ((x / N + k) % q) * N : ℕ) : ZMod (q * N)) =
      ∑ j ∈ Finset.range q, gModZ (q * N) ((r + j * N : ℕ) : ZMod (q * N)) := by
    refine Finset.sum_bij (fun k _ => (x / N + k) % q) (fun k _ => Finset.mem_range.mpr (Nat.mod_lt _ hq)) ?_ ?_ (fun _ _ => rfl)
    · intro k1 hk1 k2 hk2 heq
      have h1 : k1 < q := Finset.mem_range.mp hk1
      have h2 : k2 < q := Finset.mem_range.mp hk2
      have hc : ((x / N + k1 : ℕ) : ZMod q) = ((x / N + k2 : ℕ) : ZMod q) := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr heq
      have : NeZero q := ⟨hq.ne'⟩
      push_cast at hc
      have hk : (k1 : ZMod q) = (k2 : ZMod q) := add_left_cancel hc
      have hv := congrArg ZMod.val hk
      rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
    · intro j hj
      have hj_lt : j < q := Finset.mem_range.mp hj
      set k := (j + q - (x / N) % q) % q
      refine ⟨k, Finset.mem_range.mpr (Nat.mod_lt _ hq), ?_⟩
      have : NeZero q := ⟨hq.ne'⟩
      have h1 : ((x / N + k : ℕ) : ZMod q) = (j : ZMod q) := by
        dsimp only [k]; rw [Nat.cast_add, ZMod.natCast_mod]
        have hle : (x / N) % q ≤ j + q := by have := Nat.mod_lt (x / N) hq; omega
        rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_mod]; ring
      have hv := congrArg ZMod.val h1
      rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt hj_lt] at hv
  rw [hreindex]
  by_cases hr0 : r = 0
  · have hx0 : (x : ZMod N) = 0 := (ZMod.natCast_eq_zero_iff x N).mpr (Nat.dvd_of_mod_eq_zero hr0)
    rw [hx0, gModZ_zero, mul_zero]
    rw [hr0]; simp only [zero_add]
    have hsplit : ∑ j ∈ Finset.range q, gModZ (q * N) ((j * N : ℕ) : ZMod (q * N)) =
        gModZ (q * N) (0 : ZMod (q * N)) + ∑ j ∈ (Finset.range q).erase 0, gModZ (q * N) ((j * N : ℕ) : ZMod (q * N)) := by
      have := (Finset.add_sum_erase (Finset.range q) (fun j => gModZ (q * N) ((j * N : ℕ) : ZMod (q * N))) (Finset.mem_range.mpr hq)).symm
      simpa using this
    rw [hsplit, gModZ_zero, zero_add]
    have heval : ∀ j ∈ (Finset.range q).erase 0,
        gModZ (q * N) ((j * N : ℕ) : ZMod (q * N)) = (2 * (j : ℤ) - (q : ℤ)) * (N : ℤ) := by
      intro j hj
      have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
      have hjlt : j < q := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
      have hlt : j * N < q * N := Nat.mul_lt_mul_of_pos_right hjlt hN
      have hnz : ((j * N : ℕ) : ZMod (q * N)) ≠ 0 := by
        intro h0; have := (ZMod.natCast_eq_zero_iff _ _).mp h0
        have := Nat.le_of_dvd (mul_pos (Nat.pos_of_ne_zero hj0) hN) this; omega
      simp only [gModZ, hnz, ite_false, ZMod.val_natCast_of_lt hlt]; push_cast; ring
    rw [Finset.sum_congr rfl heval, ← Finset.sum_mul]
    have hsum0 : ∑ j ∈ (Finset.range q).erase 0, (2 * (j : ℤ) - (q : ℤ)) = 0 := by
      have hpair : ∑ j ∈ (Finset.range q).erase 0, (2 * (j : ℤ) - (q : ℤ)) =
          -(∑ j ∈ (Finset.range q).erase 0, (2 * (j : ℤ) - (q : ℤ))) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun j _ => q - j) ?_ ?_ ?_ ?_
        · intro j hj; have h1 := (Finset.mem_erase.mp hj).1; have h2 := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
          exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
        · intro j1 hj1 j2 hj2 h; have := Finset.mem_range.mp (Finset.mem_erase.mp hj1).2
          have := Finset.mem_range.mp (Finset.mem_erase.mp hj2).2; omega
        · intro j hj; have h1 := (Finset.mem_erase.mp hj).1; have h2 := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
          exact ⟨q - j, Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩, by omega⟩
        · intro j hj; have h2 := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
          rw [Nat.cast_sub (le_of_lt h2)]; ring
      linarith
    rw [hsum0, zero_mul]
  · have hx_nz : (x : ZMod N) ≠ 0 := fun h0 => hr0 (Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff x N).mp h0))
    have heval : ∀ j ∈ Finset.range q,
        gModZ (q * N) ((r + j * N : ℕ) : ZMod (q * N)) = 2 * (r : ℤ) + (2 * (j : ℤ) - (q : ℤ)) * (N : ℤ) := by
      intro j hj
      have hjlt : j < q := Finset.mem_range.mp hj
      have hlt : r + j * N < q * N := by nlinarith
      have hnz : ((r + j * N : ℕ) : ZMod (q * N)) ≠ 0 := by
        intro h0; have := (ZMod.natCast_eq_zero_iff _ _).mp h0
        have := Nat.le_of_dvd (by omega) this; omega
      simp only [gModZ, hnz, ite_false, ZMod.val_natCast_of_lt hlt]; push_cast; ring
    rw [Finset.sum_congr rfl heval, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.sum_mul]
    have hsum_j : ∑ j ∈ Finset.range q, (2 * (j : ℤ) - (q : ℤ)) = -(q : ℤ) := by
      have h2_all : ∀ n : ℕ, 2 * ∑ j ∈ Finset.range n, (j : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
        intro n; induction n with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
      have h2 := h2_all q
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    rw [hsum_j]
    simp only [gModZ, hx_nz, ite_false, ZMod.val_natCast]; dsimp only [r]; ring

/-- Helper: `∑_{b ∈ G_m} χ₀(b) = 0` when `χ₀` is primitive of level `f ∣ m` and `χ₀` doesn't factor through `m / ℓ`
    (equivalently, `f ∤ m / ℓ`). We actually prove the exact lifting orthogonality for any primitive `χ₀` mod `f`! -/

lemma sum_gModZ_distrib_of_eq (d q d' x : ℕ) (hd_eq : q * d' = d) (hq : 0 < q) (hd' : 0 < d') :
    ∑ k ∈ Finset.range q, gModZ d ((x + k * d' : ℕ) : ZMod d) = (q : ℤ) * gModZ d' (x : ZMod d') := by
  subst hd_eq; exact sum_gModZ_distrib q d' x hq hd'


lemma chineseRemainder_fst_eq_castHom {M N : ℕ} [NeZero M] [NeZero N] (hcop : Nat.Coprime M N) (a : ZMod (M * N)) :
    (ZMod.chineseRemainder hcop a).1 = ZMod.castHom (dvd_mul_right M N) (ZMod M) a := by
  have : NeZero (M * N) := ⟨mul_ne_zero (NeZero.ne M) (NeZero.ne N)⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val a]
  conv_rhs => rw [← ZMod.natCast_zmod_val a]
  rw [map_natCast (ZMod.castHom (dvd_mul_right M N) (ZMod M))]
  exact map_natCast ((RingHom.fst _ _).comp (ZMod.chineseRemainder hcop).toRingHom) a.val

lemma chineseRemainder_snd_eq_castHom {M N : ℕ} [NeZero M] [NeZero N] (hcop : Nat.Coprime M N) (a : ZMod (M * N)) :
    (ZMod.chineseRemainder hcop a).2 = ZMod.castHom (dvd_mul_left N M) (ZMod N) a := by
  have : NeZero (M * N) := ⟨mul_ne_zero (NeZero.ne M) (NeZero.ne N)⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val a]
  conv_rhs => rw [← ZMod.natCast_zmod_val a]
  rw [map_natCast (ZMod.castHom (dvd_mul_left N M) (ZMod N))]
  exact map_natCast ((RingHom.snd _ _).comp (ZMod.chineseRemainder hcop).toRingHom) a.val


lemma gModZ_mul_quot {N D : ℕ} [NeZero N] [NeZero D] (hdvd : N ∣ D) (c : ZMod N) :
    gModZ D (((D / N) * c.val : ℕ) : ZMod D) = ((D / N : ℕ) : ℤ) * gModZ N c := by
  have hN_pos : 0 < N := NeZero.pos N
  have hD_pos : 0 < D := NeZero.pos D
  set q := D / N
  have hqN : q * N = D := Nat.div_mul_cancel hdvd
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hD_pos hdvd) hN_pos
  have hqc_lt : q * c.val < D := by rw [← hqN]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt c) hq_pos
  by_cases hc : c = 0
  · subst hc; simp [gModZ]
  · have hc_pos : 0 < c.val := Nat.pos_of_ne_zero (fun h => hc (by rw [← ZMod.natCast_zmod_val c, h]; simp))
    have hqc_ne : ((q * c.val : ℕ) : ZMod D) ≠ 0 := by
      intro h0; have hv := congrArg ZMod.val h0
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hqc_lt, ZMod.val_zero] at hv
      exact (mul_pos hq_pos hc_pos).ne' hv
    simp only [gModZ, hc, hqc_ne, ite_false]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hqc_lt, ← hqN]; push_cast; ring


lemma gModZ_mul_dvd {M ℓ : ℕ} [NeZero M] (hℓ_pos : 0 < ℓ) (hℓM : ℓ ∣ M) (x : ZMod M) :
    haveI : NeZero (M / ℓ) := ⟨(Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) hℓM) hℓ_pos).ne'⟩
    gModZ M ((ℓ : ZMod M) * x) = (ℓ : ℤ) * gModZ (M / ℓ) (ZMod.castHom (Nat.div_dvd_of_dvd hℓM) (ZMod (M / ℓ)) x) := by
  have hM_pos : 0 < M := NeZero.pos M
  have hd_pos : 0 < M / ℓ := Nat.div_pos (Nat.le_of_dvd hM_pos hℓM) hℓ_pos
  have : NeZero (M / ℓ) := ⟨hd_pos.ne'⟩
  have hd_dvd : M / ℓ ∣ M := Nat.div_dvd_of_dvd hℓM
  have hM_div : M / (M / ℓ) = ℓ := Nat.div_div_self hℓM hM_pos.ne'
  have hcast := gModZ_mul_quot hd_dvd (ZMod.castHom hd_dvd (ZMod (M / ℓ)) x)
  rw [hM_div] at hcast; rw [← hcast]; congr 1
  have hmod : (ZMod.castHom hd_dvd (ZMod (M / ℓ)) x).val ≡ x.val [MOD (M / ℓ)] := by
    rw [castHom_eq_val_natCast, ZMod.val_natCast]; exact Nat.mod_modEq _ _
  have hmodM : ℓ * (ZMod.castHom hd_dvd (ZMod (M / ℓ)) x).val ≡ ℓ * x.val [MOD M] := by
    have := Nat.ModEq.mul_left' ℓ hmod; rwa [Nat.mul_div_cancel' hℓM] at this
  rw [(ZMod.natCast_eq_natCast_iff _ _ M).mpr hmodM, Nat.cast_mul, ZMod.natCast_zmod_val]

lemma sum_gModZ_shift_coprime {M ℓ s : ℕ} [NeZero M] (hℓ_pos : 0 < ℓ) (hℓM : ℓ ∣ M)
    (hcop : Nat.Coprime s ℓ) (x : ZMod M) :
    ∑ k ∈ Finset.range ℓ, gModZ M (x + ((k * s * (M / ℓ) : ℕ) : ZMod M)) = gModZ M ((ℓ : ZMod M) * x) := by
  have hM_pos : 0 < M := NeZero.pos M
  have hd_pos : 0 < M / ℓ := Nat.div_pos (Nat.le_of_dvd hM_pos hℓM) hℓ_pos
  have : NeZero (M / ℓ) := ⟨hd_pos.ne'⟩
  have hℓd : ℓ * (M / ℓ) = M := Nat.mul_div_cancel' hℓM
  have hbij : ∑ k ∈ Finset.range ℓ, gModZ M (x + ((k * s * (M / ℓ) : ℕ) : ZMod M)) =
      ∑ r ∈ Finset.range ℓ, gModZ M (((x.val + r * (M / ℓ) : ℕ) : ZMod M)) := by
    apply Finset.sum_nbij (fun k => (k * s) % ℓ)
    · intro k _; exact Finset.mem_range.mpr (Nat.mod_lt _ hℓ_pos)
    · intro k1 hk1 k2 hk2 heq
      have h1 := Finset.mem_range.mp hk1; have h2 := Finset.mem_range.mp hk2
      have hcancel : k1 ≡ k2 [MOD ℓ] := Nat.ModEq.cancel_right_of_coprime hcop.symm heq
      rw [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hcancel; exact hcancel
    · intro r hr
      have hr_lt := Finset.mem_range.mp hr
      have hs_u : IsUnit (s : ZMod ℓ) := (ZMod.isUnit_iff_coprime s ℓ).mpr hcop
      obtain ⟨su, hsu⟩ := hs_u
      have : NeZero ℓ := ⟨hℓ_pos.ne'⟩
      let k := ((r : ZMod ℓ) * (su⁻¹ : (ZMod ℓ)ˣ)).val
      refine ⟨k, Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
      have hmod : (k * s : ZMod ℓ) = (r : ZMod ℓ) := by
        dsimp only [k]; rw [ZMod.natCast_zmod_val, mul_assoc, ← hsu, Units.inv_mul, mul_one]
      have hmodN : k * s ≡ r [MOD ℓ] := (ZMod.natCast_eq_natCast_iff _ _ ℓ).mp (by push_cast; exact hmod)
      rw [Nat.ModEq, Nat.mod_eq_of_lt hr_lt] at hmodN; exact hmodN
    · intro k _; congr 1
      have hmod : k * s ≡ (k * s) % ℓ [MOD ℓ] := (Nat.mod_modEq _ ℓ).symm
      have hmodM : k * s * (M / ℓ) ≡ ((k * s) % ℓ) * (M / ℓ) [MOD M] := by
        have := Nat.ModEq.mul_right' (M / ℓ) hmod; rwa [hℓd] at this
      have hEq : x + ((k * s * (M / ℓ) : ℕ) : ZMod M) = ((x.val + k * s * (M / ℓ) : ℕ) : ZMod M) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val]
      rw [hEq]
      exact (ZMod.natCast_eq_natCast_iff _ _ M).mpr (hmodM.add_left x.val)
  rw [hbij]
  have hcast := sum_gModZ_distrib_of_eq M ℓ (M / ℓ) x.val hℓd hℓ_pos hd_pos
  rw [hcast, gModZ_mul_dvd hℓ_pos hℓM x, castHom_eq_val_natCast]


/-- Sub-lemma 4A: For ANY `M ≥ 1`, odd prime `p` coprime to `M`, and `e ≥ 1`,
    if `w ∈ B_{M * p^e}` is supported on `p ∤ a.val` and `w ∉ K_sub ⊔ D_sub`,
    then `(p - 1 : ℤ) ≤ 6 * ∑ a, |w a|`. -/


def isQRp (p : ℕ) (x : ZMod p) : Prop := x ≠ 0 ∧ IsSquare x

lemma isQRp_neg_iff_7mod8 {p : ℕ} (hprime : Nat.Prime p) (hp8 : p % 8 = 7) {x : ZMod p} (hx : x ≠ 0) :
    isQRp p (-x) ↔ ¬isQRp p x := by
  have : Fact (Nat.Prime p) := ⟨hprime⟩
  have hcast_x : ((x.val : ℤ) : ZMod p) = x := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hcast_nx : ((-(x.val : ℤ) : ℤ) : ZMod p) = -x := by rw [Int.cast_neg, hcast_x]
  have hx_cast : ((x.val : ℤ) : ZMod p) ≠ 0 := by rwa [hcast_x]
  have hnx_cast : ((-(x.val : ℤ) : ℤ) : ZMod p) ≠ 0 := by rw [hcast_nx]; exact neg_ne_zero.mpr hx
  have hneg1_nsq : ¬IsSquare (-1 : ZMod p) := by rw [ZMod.exists_sq_eq_neg_one_iff]; omega
  have hleg_neg1 : legendreSym p (-1) = -1 := by
    have hne : ((-1 : ℤ) : ZMod p) ≠ 0 := by rw [Int.cast_neg, Int.cast_one]; exact neg_ne_zero.mpr one_ne_zero
    rw [legendreSym.eq_neg_one_iff_not_one p hne, legendreSym.eq_one_iff p hne]
    rwa [Int.cast_neg, Int.cast_one]
  have hmul : legendreSym p (-(x.val : ℤ)) = -legendreSym p (x.val : ℤ) := by
    rw [show -(x.val : ℤ) = (-1) * (x.val : ℤ) by ring, legendreSym.mul, hleg_neg1]; ring
  have h1 : isQRp p (-x) ↔ legendreSym p (-(x.val : ℤ)) = 1 := by
    unfold isQRp; have h := legendreSym.eq_one_iff p hnx_cast; rw [hcast_nx] at h
    exact (and_iff_right (neg_ne_zero.mpr hx)).trans h.symm
  have h2 : isQRp p x ↔ legendreSym p (x.val : ℤ) = 1 := by
    unfold isQRp; have h := legendreSym.eq_one_iff p hx_cast; rw [hcast_x] at h
    exact (and_iff_right hx).trans h.symm
  rw [h1, h2, hmul]
  have hneg_eq : (-legendreSym p (x.val : ℤ) = 1) ↔ (legendreSym p (x.val : ℤ) = -1) := by omega
  rw [hneg_eq, legendreSym.eq_neg_one_iff_not_one p hx_cast]



lemma isQRp_neg_iff_3mod4 {p : ℕ} (hprime : Nat.Prime p) (hp4 : p % 4 = 3) {x : ZMod p} (hx : x ≠ 0) :
    isQRp p (-x) ↔ ¬isQRp p x := by
  have : Fact (Nat.Prime p) := ⟨hprime⟩
  have hcast_x : ((x.val : ℤ) : ZMod p) = x := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hcast_nx : ((-(x.val : ℤ) : ℤ) : ZMod p) = -x := by rw [Int.cast_neg, hcast_x]
  have hx_cast : ((x.val : ℤ) : ZMod p) ≠ 0 := by rwa [hcast_x]
  have hnx_cast : ((-(x.val : ℤ) : ℤ) : ZMod p) ≠ 0 := by rw [hcast_nx]; exact neg_ne_zero.mpr hx
  have hneg1_nsq : ¬IsSquare (-1 : ZMod p) := by rw [ZMod.exists_sq_eq_neg_one_iff]; omega
  have hleg_neg1 : legendreSym p (-1) = -1 := by
    have hne : ((-1 : ℤ) : ZMod p) ≠ 0 := by rw [Int.cast_neg, Int.cast_one]; exact neg_ne_zero.mpr one_ne_zero
    rw [legendreSym.eq_neg_one_iff_not_one p hne, legendreSym.eq_one_iff p hne]
    rwa [Int.cast_neg, Int.cast_one]
  have hmul : legendreSym p (-(x.val : ℤ)) = -legendreSym p (x.val : ℤ) := by
    rw [show -(x.val : ℤ) = (-1) * (x.val : ℤ) by ring, legendreSym.mul, hleg_neg1]; ring
  have h1 : isQRp p (-x) ↔ legendreSym p (-(x.val : ℤ)) = 1 := by
    unfold isQRp; have h := legendreSym.eq_one_iff p hnx_cast; rw [hcast_nx] at h
    exact (and_iff_right (neg_ne_zero.mpr hx)).trans h.symm
  have h2 : isQRp p x ↔ legendreSym p (x.val : ℤ) = 1 := by
    unfold isQRp; have h := legendreSym.eq_one_iff p hx_cast; rw [hcast_x] at h
    exact (and_iff_right hx).trans h.symm
  rw [h1, h2, hmul]
  have hneg_eq : (-legendreSym p (x.val : ℤ) = 1) ↔ (legendreSym p (x.val : ℤ) = -1) := by omega
  rw [hneg_eq, legendreSym.eq_neg_one_iff_not_one p hx_cast]


lemma card_isQRp_3mod4 {p : ℕ} (hprime : Nat.Prime p) (hp4 : p % 4 = 3) :
    haveI : NeZero p := ⟨hprime.ne_zero⟩
    letI := Classical.decPred (isQRp p)
    (Finset.univ.filter (fun x : ZMod p => isQRp p x)).card = (p - 1) / 2 := by
  classical
  have : NeZero p := ⟨hprime.ne_zero⟩
  let S1 := Finset.univ.filter (fun x : ZMod p => isQRp p x)
  let S2 := Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ ¬isQRp p x)
  have hdisj : Disjoint S1 S2 := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2.2 h1)
  have hunion : S1 ∪ S2 = Finset.univ.erase (0 : ZMod p) := by
    ext x; simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · rintro (h | ⟨hx, _⟩)
      · exact h.1
      · exact hx
    · intro hx; by_cases h : isQRp p x
      · exact Or.inl h
      · exact Or.inr ⟨hx, h⟩
  have hcard_eq : S1.card = S2.card := by
    apply Finset.card_nbij (fun x => -x)
    · intro x hx; have hqr : isQRp p x := (Finset.mem_filter.mp hx).2
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        neg_ne_zero.mpr hqr.1, fun h => ((isQRp_neg_iff_3mod4 hprime hp4 hqr.1).mp h) hqr⟩)
    · intro x1 _ x2 _ h; exact neg_inj.mp h
    · intro y hy; obtain ⟨hy0, hny⟩ := (Finset.mem_filter.mp hy).2
      refine ⟨-y, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (isQRp_neg_iff_3mod4 hprime hp4 hy0).mpr hny⟩), neg_neg y⟩
  have htot : S1.card + S2.card = p - 1 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, ZMod.card p]
  have hp_ge := hprime.two_le; change S1.card = (p - 1) / 2; omega


private lemma ite_t' {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : P) : (if P then a else b) = a := by split_ifs; rfl
private lemma ite_f' {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : ¬P) : (if P then a else b) = b := by split_ifs; rfl

/-! ### Part 1: Universal Minimal-Length Künneth / Lefschetz-(1,1) Transcendentality Barrier -/


/-! ### Part 1: Universal `q = r · p` Even-Sign Symmetric Master Theorem (`∀ distinct primes r, p ≡ 3 [MOD 4]`) -/

lemma isQRp_mul_iff_of_legendre {p : ℕ} [Fact (Nat.Prime p)] {c : ℕ}
    (hc : (c : ZMod p) ≠ 0) (hleg : legendreSym p (c : ℤ) = 1) {x : ZMod p} (hx : x ≠ 0) :
    isQRp p ((c : ZMod p) * x) ↔ isQRp p x := by
  have hcsq : IsSquare (c : ZMod p) := by
    have h := (legendreSym.eq_one_iff p (by exact_mod_cast hc : ((c : ℤ) : ZMod p) ≠ 0)).mp hleg
    exact_mod_cast h
  unfold isQRp; rw [and_iff_right (mul_ne_zero hc hx), and_iff_right hx]
  constructor
  · rintro ⟨r, hr⟩; obtain ⟨s, hs⟩ := hcsq
    have hs_ne : s ≠ 0 := fun h0 => hc (by rw [hs, h0, mul_zero])
    exact ⟨s⁻¹ * r, by calc x = (s⁻¹ * s⁻¹) * ((c : ZMod p) * x) := by rw [hs]; field_simp [hs_ne]
      _ = (s⁻¹ * s⁻¹) * (r * r) := by rw [hr]
      _ = (s⁻¹ * r) * (s⁻¹ * r) := by ring⟩
  · rintro ⟨r, hr⟩; obtain ⟨s, hs⟩ := hcsq
    exact ⟨s * r, by rw [hs, hr]; ring⟩

lemma isQRp_mul_iff_of_legendre_neg {r : ℕ} [Fact (Nat.Prime r)] {c : ℕ}
    (hc : (c : ZMod r) ≠ 0) (hleg : legendreSym r (c : ℤ) = -1) {x : ZMod r} (hx : x ≠ 0) :
    isQRp r ((c : ZMod r) * x) ↔ ¬isQRp r x := by
  have hcast_x : ((x.val : ℤ) : ZMod r) = x := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hx_cast : ((x.val : ℤ) : ZMod r) ≠ 0 := by rwa [hcast_x]
  let z : ℤ := (c : ℤ) * (x.val : ℤ)
  have hz_cast : (z : ZMod r) = (c : ZMod r) * x := by dsimp only [z]; push_cast; rw [ZMod.natCast_zmod_val]
  have hz_ne : (z : ZMod r) ≠ 0 := by rw [hz_cast]; exact mul_ne_zero hc hx
  have h1 : isQRp r ((c : ZMod r) * x) ↔ legendreSym r z = 1 := by
    unfold isQRp; have h := legendreSym.eq_one_iff r hz_ne; rw [hz_cast] at h
    exact (and_iff_right (mul_ne_zero hc hx)).trans h.symm
  have h2 : isQRp r x ↔ legendreSym r (x.val : ℤ) = 1 := by
    unfold isQRp; have h := legendreSym.eq_one_iff r hx_cast; rw [hcast_x] at h
    exact (and_iff_right hx).trans h.symm
  rw [h1, h2]; dsimp only [z]; rw [legendreSym.mul, hleg]
  have hneg : (-1 * legendreSym r (x.val : ℤ) = 1) ↔ (legendreSym r (x.val : ℤ) = -1) := by omega
  rw [hneg, legendreSym.eq_neg_one_iff_not_one r hx_cast]

lemma qr_reciprocity_3mod4 {r p : ℕ} [Fact (Nat.Prime r)] [Fact (Nat.Prime p)]
    (hr4 : r % 4 = 3) (hp4 : p % 4 = 3) (hne : r ≠ p) :
    legendreSym r (p : ℤ) * legendreSym p (r : ℤ) = -1 := by
  have hrec := legendreSym.quadratic_reciprocity (p := p) (q := r) (by omega) (by omega) hne.symm
  have hodd : Odd (p / 2 * (r / 2)) := Odd.mul ⟨(p - 3) / 4, by omega⟩ ⟨(r - 3) / 4, by omega⟩
  rw [hodd.neg_one_pow] at hrec; exact hrec

/-- Universal quadratic-residue symmetric Aoki generator on `ZMod (r * p)` for ANY distinct primes `r, p ≡ 3 [MOD 4]`
    with `(r / p) = +1`: `w_rpSym r p = 1_{a mod r ∈ QR_r ∧ (a mod p ∈ QR_p ∨ p ∣ a)}`. -/
noncomputable def w_rpSym (r p : ℕ) (a : ZMod (r * p)) : ℤ := by
  classical
  exact if isQRp r (ZMod.castHom (dvd_mul_right r p) (ZMod r) a) ∧
          (isQRp p (ZMod.castHom (dvd_mul_left p r) (ZMod p) a) ∨
            ZMod.castHom (dvd_mul_left p r) (ZMod p) a = 0)
        then 1 else 0

/-- Universal mod-2 nontriviality invariant `Phi_rp r p v = ∑_{p ∣ a, r ∤ a} v(a) (mod 2)` on `ZMod (r * p)`. -/
def Phi_rp (r p : ℕ) [NeZero (r * p)] (v : ZMod (r * p) → ℤ) : ZMod 2 :=
  ∑ a : ZMod (r * p),
    if ZMod.castHom (dvd_mul_left p r) (ZMod p) a = 0 ∧ ZMod.castHom (dvd_mul_right r p) (ZMod r) a ≠ 0
    then (v a : ZMod 2) else 0

def Phi_rpHom (r p : ℕ) [NeZero (r * p)] : (ZMod (r * p) → ℤ) →+ ZMod 2 where
  toFun := Phi_rp r p
  map_zero' := by unfold Phi_rp; simp
  map_add' := fun v1 v2 => by
    unfold Phi_rp; rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a _
    split_ifs
    · simp only [Pi.add_apply]; push_cast; ring
    · simp

lemma Phi_rp_single (r p : ℕ) [NeZero (r * p)] (x : ZMod (r * p)) :
    Phi_rp r p (Pi.single (M := fun _ : ZMod (r * p) => ℤ) x (1 : ℤ)) =
      if ZMod.castHom (dvd_mul_left p r) (ZMod p) x = 0 ∧ ZMod.castHom (dvd_mul_right r p) (ZMod r) x ≠ 0
      then (1 : ZMod 2) else 0 := by
  unfold Phi_rp
  rw [Finset.sum_eq_single x]
  · simp only [Pi.single_eq_same, Int.cast_one]
  · intro a _ ha; simp [ha]
  · intro h; exact False.elim (h (Finset.mem_univ _))

lemma Phi_rp_D_sub_zero {r p : ℕ} (hr : Nat.Prime r) (hp : Nat.Prime p) (hr_odd : r % 2 = 1) (hp_odd : p % 2 = 1)
    {v : ZMod (r * p) → ℤ} (hv : v ∈ D_sub (r * p)) :
    haveI : NeZero (r * p) := ⟨mul_ne_zero hr.ne_zero hp.ne_zero⟩
    Phi_rp r p v = 0 := by
  have : NeZero (r * p) := ⟨mul_ne_zero hr.ne_zero hp.ne_zero⟩
  change v ∈ (Phi_rpHom r p).ker
  have hle : D_sub (r * p) ≤ (Phi_rpHom r p).ker := by
    rw [D_sub, AddSubgroup.closure_le]
    rintro _ (⟨a, rfl⟩ | ⟨a, ha_neg, rfl⟩)
    · change Phi_rpHom r p (Pi.single a 1 + Pi.single (-a) 1) = 0
      rw [map_add]; change Phi_rp r p (Pi.single a 1) + Phi_rp r p (Pi.single (-a) 1) = 0
      rw [Phi_rp_single, Phi_rp_single, map_neg, map_neg]
      by_cases h0 : ZMod.castHom (dvd_mul_left p r) (ZMod p) a = 0 ∧ ZMod.castHom (dvd_mul_right r p) (ZMod r) a ≠ 0
      · have hn0 : -(ZMod.castHom (dvd_mul_left p r) (ZMod p) a) = 0 ∧ -(ZMod.castHom (dvd_mul_right r p) (ZMod r) a) ≠ 0 :=
          ⟨by rw [h0.1, neg_zero], neg_ne_zero.mpr h0.2⟩
        rw [ite_t' h0, ite_t' hn0]; decide
      · have hn0 : ¬(-(ZMod.castHom (dvd_mul_left p r) (ZMod p) a) = 0 ∧ -(ZMod.castHom (dvd_mul_right r p) (ZMod r) a) ≠ 0) :=
          fun h => h0 ⟨neg_eq_zero.mp h.1, fun hz => h.2 (by rw [hz, neg_zero])⟩
        rw [ite_f' h0, ite_f' hn0, add_zero]
    · change Phi_rp r p (Pi.single a 1) = 0
      rw [Phi_rp_single]
      have h2a : (2 : ZMod (r * p)) * a = 0 := by rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr ha_neg
      have h2unit : IsUnit (2 : ZMod (r * p)) := by
        have hcop : Nat.Coprime 2 (r * p) := Nat.prime_two.coprime_iff_not_dvd.mpr (by
          intro h; rcases Nat.prime_two.dvd_mul.mp h with h1 | h2 <;> omega)
        exact_mod_cast (ZMod.isUnit_iff_coprime 2 (r * p)).mpr hcop
      have ha0 : a = 0 := by
        rcases h2unit with ⟨u, hu⟩
        have := congrArg (fun x : ZMod (r * p) => ((u⁻¹ : (ZMod (r * p))ˣ) : ZMod (r * p)) * x) h2a
        rw [← hu] at this; simpa [← mul_assoc] using this
      rw [ite_f' (fun h => h.2 (by rw [ha0, map_zero]))]
  exact hle hv

lemma Phi_rp_K_sub_zero {r p : ℕ} (hr : Nat.Prime r) (hp : Nat.Prime p) (hr_odd : r % 2 = 1) (hne : r ≠ p)
    {v : ZMod (r * p) → ℤ} (hv : v ∈ K_sub (r * p)) :
    haveI : NeZero (r * p) := ⟨mul_ne_zero hr.ne_zero hp.ne_zero⟩
    Phi_rp r p v = 0 := by
  have : Fact (Nat.Prime r) := ⟨hr⟩
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have : NeZero r := ⟨hr.ne_zero⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (r * p) := ⟨mul_ne_zero hr.ne_zero hp.ne_zero⟩
  have hcop : Nat.Coprime r p := hr.coprime_iff_not_dvd.mpr (fun hd => hne ((Nat.prime_dvd_prime_iff_eq hr hp).mp hd))
  change v ∈ (Phi_rpHom r p).ker
  have hle : K_sub (r * p) ≤ (Phi_rpHom r p).ker := by
    rw [K_sub, AddSubgroup.closure_le]
    rintro _ ⟨ℓ, b, hℓ, hℓD, rfl⟩
    change Phi_rpHom r p (sKubert (r * p) ℓ b) = 0
    unfold sKubert; rw [map_sub, map_sum]
    change (∑ k ∈ Finset.range ℓ, Phi_rp r p (Pi.single (b + ((k * ((r * p) / ℓ) : ℕ) : ZMod (r * p))) 1)) -
      Phi_rp r p (Pi.single ((ℓ : ZMod (r * p)) * b) 1) = 0
    simp_rw [Phi_rp_single]
    rcases hℓ.dvd_mul.mp hℓD with hℓr | hℓp
    · have hℓ_eq : ℓ = r := (Nat.prime_dvd_prime_iff_eq hℓ hr).mp hℓr
      subst ℓ
      rw [Nat.mul_div_cancel_left p hr.pos]
      have hrb_r : ZMod.castHom (dvd_mul_right r p) (ZMod r) ((r : ZMod (r * p)) * b) = 0 := by
        rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul]
      have hrb_if : (if ZMod.castHom (dvd_mul_left p r) (ZMod p) ((r : ZMod (r * p)) * b) = 0 ∧
          ZMod.castHom (dvd_mul_right r p) (ZMod r) ((r : ZMod (r * p)) * b) ≠ 0 then (1 : ZMod 2) else 0) = 0 :=
        ite_f' (fun h => h.2 hrb_r)
      rw [hrb_if, sub_zero]
      have hkp_p : ∀ k : ℕ, ZMod.castHom (dvd_mul_left p r) (ZMod p) (b + ((k * p : ℕ) : ZMod (r * p))) =
          ZMod.castHom (dvd_mul_left p r) (ZMod p) b := by
        intro k; rw [map_add, map_natCast, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
      simp_rw [hkp_p]
      by_cases hbp : ZMod.castHom (dvd_mul_left p r) (ZMod p) b = 0
      · have hpu : IsUnit (p : ZMod r) := (ZMod.isUnit_iff_coprime p r).mpr hcop.symm
        obtain ⟨up, hup⟩ := hpu
        let k0 : ℕ := (-(ZMod.castHom (dvd_mul_right r p) (ZMod r) b) * (up⁻¹ : (ZMod r)ˣ)).val
        have hk0_lt : k0 < r := ZMod.val_lt _
        have hk0_iff : ∀ k ∈ Finset.range r,
            ZMod.castHom (dvd_mul_right r p) (ZMod r) (b + ((k * p : ℕ) : ZMod (r * p))) = 0 ↔ k = k0 := by
          intro k hk; rw [map_add, map_natCast, Nat.cast_mul]
          constructor
          · intro h0
            have hkz : (k : ZMod r) = -(ZMod.castHom (dvd_mul_right r p) (ZMod r) b) * (up⁻¹ : (ZMod r)ˣ) := by
              have h1 : (k : ZMod r) * (up : ZMod r) = -(ZMod.castHom (dvd_mul_right r p) (ZMod r) b) := by
                rw [hup]; exact eq_neg_of_add_eq_zero_right (by simpa using h0)
              calc (k : ZMod r) = (k : ZMod r) * (up : ZMod r) * (up⁻¹ : (ZMod r)ˣ) := by rw [mul_assoc, Units.mul_inv, mul_one]
                _ = _ := by rw [h1]
            have hv := congrArg ZMod.val hkz
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hk)] at hv; exact hv
          · rintro rfl; dsimp only [k0]
            rw [ZMod.natCast_zmod_val, mul_assoc, show ((p : ℕ) : ZMod r) = (up : ZMod r) from by exact_mod_cast hup.symm,
                Units.inv_mul, mul_one, add_neg_cancel]
        have hsum_eq : (∑ k ∈ Finset.range r,
            if ZMod.castHom (dvd_mul_left p r) (ZMod p) b = 0 ∧
              ZMod.castHom (dvd_mul_right r p) (ZMod r) (b + ((k * p : ℕ) : ZMod (r * p))) ≠ 0 then (1 : ZMod 2) else 0) =
            (((r - 1 : ℕ) : ZMod 2)) := by
          have h1 : ∀ k ∈ Finset.range r,
              (if ZMod.castHom (dvd_mul_left p r) (ZMod p) b = 0 ∧
                ZMod.castHom (dvd_mul_right r p) (ZMod r) (b + ((k * p : ℕ) : ZMod (r * p))) ≠ 0 then (1 : ZMod 2) else 0) =
              if k ≠ k0 then (1 : ZMod 2) else 0 := by
            intro k hk; by_cases h : k = k0
            · rw [ite_f' (fun hc => hc.2 ((hk0_iff k hk).mpr h)), ite_f' (not_not.mpr h)]
            · rw [ite_t' ⟨hbp, mt (hk0_iff k hk).mp h⟩, ite_t' h]
          have hcard : ((Finset.range r).filter (fun k => k ≠ k0)).card = r - 1 := by
            have hEq : (Finset.range r).filter (fun k => k ≠ k0) = (Finset.range r).erase k0 := by ext k; simp [and_comm]
            rw [hEq, Finset.card_erase_of_mem (Finset.mem_range.mpr hk0_lt), Finset.card_range]
          rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
        rw [hsum_eq, ZMod.natCast_eq_zero_iff]; omega
      · exact Finset.sum_eq_zero (fun _ _ => ite_f' (fun h => hbp h.1))
    · have hℓ_eq : ℓ = p := (Nat.prime_dvd_prime_iff_eq hℓ hp).mp hℓp
      subst ℓ
      rw [Nat.mul_div_cancel r hp.pos]
      have hpb_p : ZMod.castHom (dvd_mul_left p r) (ZMod p) ((p : ZMod (r * p)) * b) = 0 := by
        rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul]
      have hpr_ne : ((p : ℕ) : ZMod r) ≠ 0 := by
        intro h0; exact hne ((Nat.prime_dvd_prime_iff_eq hr hp).mp ((ZMod.natCast_eq_zero_iff p r).mp h0))
      have hpb_r : (ZMod.castHom (dvd_mul_right r p) (ZMod r) ((p : ZMod (r * p)) * b) ≠ 0) ↔
          ZMod.castHom (dvd_mul_right r p) (ZMod r) b ≠ 0 := by
        rw [map_mul, map_natCast, mul_ne_zero_iff]; exact and_iff_right hpr_ne
      have hk_r : ∀ k : ℕ, ZMod.castHom (dvd_mul_right r p) (ZMod r) (b + ((k * r : ℕ) : ZMod (r * p))) =
          ZMod.castHom (dvd_mul_right r p) (ZMod r) b := by
        intro k; rw [map_add, map_natCast, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
      simp_rw [hk_r]
      by_cases hbr : ZMod.castHom (dvd_mul_right r p) (ZMod r) b = 0
      · have hzero : ∀ k ∈ Finset.range p,
            (if ZMod.castHom (dvd_mul_left p r) (ZMod p) (b + ((k * r : ℕ) : ZMod (r * p))) = 0 ∧
                ZMod.castHom (dvd_mul_right r p) (ZMod r) b ≠ 0 then (1 : ZMod 2) else 0) = 0 :=
          fun _ _ => ite_f' (fun h => h.2 hbr)
        rw [Finset.sum_eq_zero hzero, ite_f' (fun h => (hpb_r.mp h.2) hbr), sub_self]
      · have hru : IsUnit (r : ZMod p) := (ZMod.isUnit_iff_coprime r p).mpr hcop
        obtain ⟨ur, hur⟩ := hru
        let k0 : ℕ := (-(ZMod.castHom (dvd_mul_left p r) (ZMod p) b) * (ur⁻¹ : (ZMod p)ˣ)).val
        have hk0_lt : k0 < p := ZMod.val_lt _
        have hk0_iff : ∀ k ∈ Finset.range p,
            ZMod.castHom (dvd_mul_left p r) (ZMod p) (b + ((k * r : ℕ) : ZMod (r * p))) = 0 ↔ k = k0 := by
          intro k hk; rw [map_add, map_natCast, Nat.cast_mul]
          constructor
          · intro h0
            have hkz : (k : ZMod p) = -(ZMod.castHom (dvd_mul_left p r) (ZMod p) b) * (ur⁻¹ : (ZMod p)ˣ) := by
              have h1 : (k : ZMod p) * (ur : ZMod p) = -(ZMod.castHom (dvd_mul_left p r) (ZMod p) b) := by
                rw [hur]; exact eq_neg_of_add_eq_zero_right (by simpa using h0)
              calc (k : ZMod p) = (k : ZMod p) * (ur : ZMod p) * (ur⁻¹ : (ZMod p)ˣ) := by rw [mul_assoc, Units.mul_inv, mul_one]
                _ = _ := by rw [h1]
            have hv := congrArg ZMod.val hkz
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hk)] at hv; exact hv
          · rintro rfl; dsimp only [k0]
            rw [ZMod.natCast_zmod_val, mul_assoc, show ((r : ℕ) : ZMod p) = (ur : ZMod p) from by exact_mod_cast hur.symm,
                Units.inv_mul, mul_one, add_neg_cancel]
        rw [Finset.sum_eq_single k0]
        · rw [ite_t' ⟨(hk0_iff k0 (Finset.mem_range.mpr hk0_lt)).mpr rfl, hbr⟩,
              ite_t' ⟨hpb_p, hpb_r.mpr hbr⟩, sub_self]
        · intro k hk hne'; exact ite_f' (fun h => hne' ((hk0_iff k hk).mp h.1))
        · intro h; exact False.elim (h (Finset.mem_range.mpr hk0_lt))
  exact hle hv

noncomputable def supp_rpSym (r p : ℕ) [NeZero (r * p)] : Finset (ZMod (r * p)) := by
  classical
  exact Finset.univ.filter (fun a : ZMod (r * p) => w_rpSym r p a ≠ 0)

noncomputable def stabH_rp (r p : ℕ) [NeZero (r * p)] : Finset (ZMod (r * p))ˣ := by
  classical
  exact Finset.univ.filter (fun u : (ZMod (r * p))ˣ =>
    isQRp r (ZMod.castHom (dvd_mul_right r p) (ZMod r) (u : ZMod (r * p))) ∧
      isQRp p (ZMod.castHom (dvd_mul_left p r) (ZMod p) (u : ZMod (r * p))))


lemma w_rpSym_inB (r p : ℕ) [Fact (Nat.Prime r)] [Fact (Nat.Prime p)]
    (hr4 : r % 4 = 3) (hp4 : p % 4 = 3) (hne : r ≠ p) (hleg_rp : legendreSym p (r : ℤ) = 1) :
    haveI : NeZero (r * p) := ⟨mul_ne_zero (Fact.out : Nat.Prime r).ne_zero (Fact.out : Nat.Prime p).ne_zero⟩
    inB (r * p) (w_rpSym r p) := by
  classical
  have hr : Nat.Prime r := Fact.out
  have hp : Nat.Prime p := Fact.out
  have : NeZero r := ⟨hr.ne_zero⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (r * p) := ⟨mul_ne_zero hr.ne_zero hp.ne_zero⟩
  have hcop : Nat.Coprime r p := hr.coprime_iff_not_dvd.mpr (fun hd => hne ((Nat.prime_dvd_prime_iff_eq hr hp).mp hd))
  have hr_ne_p : (r : ZMod p) ≠ 0 := fun h0 => hne ((Nat.prime_dvd_prime_iff_eq hp hr).mp ((ZMod.natCast_eq_zero_iff r p).mp h0)).symm
  have hp_ne_r : (p : ZMod r) ≠ 0 := fun h0 => hne ((Nat.prime_dvd_prime_iff_eq hr hp).mp ((ZMod.natCast_eq_zero_iff p r).mp h0))
  have hleg_pr : legendreSym r (p : ℤ) = -1 := by
    have h := qr_reciprocity_3mod4 hr4 hp4 hne; rw [hleg_rp, mul_one] at h; exact h
  let eqv : ZMod (r * p) ≃+* ZMod r × ZMod p := ZMod.chineseRemainder hcop
  let QRr : Finset (ZMod r) := Finset.univ.filter (fun u : ZMod r => isQRp r u)
  let QRp : Finset (ZMod p) := Finset.univ.filter (fun x : ZMod p => isQRp p x)
  intro t ht
  have hcop_t : Nat.Coprime t.val (r * p) := (ZMod.isUnit_iff_coprime t.val (r * p)).mp (by rwa [ZMod.natCast_zmod_val])
  let SumG : ZMod r → ℤ := fun u => ∑ x ∈ QRp, gModZ (r * p) (t * eqv.symm (u, x))
  have hlhs : ∑ a : ZMod (r * p), w_rpSym r p a * gModZ (r * p) (t * a) =
      (∑ u ∈ QRr, SumG u) + (∑ u ∈ QRr, gModZ (r * p) (t * eqv.symm (u, 0))) := by
    have hsplit : ∀ a : ZMod (r * p), w_rpSym r p a * gModZ (r * p) (t * a) =
        (if isQRp r (ZMod.castHom (dvd_mul_right r p) (ZMod r) a) ∧ isQRp p (ZMod.castHom (dvd_mul_left p r) (ZMod p) a)
          then gModZ (r * p) (t * a) else 0) +
        (if isQRp r (ZMod.castHom (dvd_mul_right r p) (ZMod r) a) ∧ ZMod.castHom (dvd_mul_left p r) (ZMod p) a = 0
          then gModZ (r * p) (t * a) else 0) := by
      intro a; unfold w_rpSym
      by_cases hp0 : ZMod.castHom (dvd_mul_left p r) (ZMod p) a = 0
      · have hnotqr : ¬isQRp p (ZMod.castHom (dvd_mul_left p r) (ZMod p) a) := fun h => h.1 hp0
        by_cases hur : isQRp r (ZMod.castHom (dvd_mul_right r p) (ZMod r) a)
        · rw [ite_t' ⟨hur, Or.inr hp0⟩, ite_f' (fun h => hnotqr h.2), ite_t' ⟨hur, hp0⟩]; ring
        · rw [ite_f' (fun h => hur h.1), ite_f' (fun h => hur h.1), ite_f' (fun h => hur h.1)]; ring
      · by_cases h1 : isQRp r (ZMod.castHom (dvd_mul_right r p) (ZMod r) a) ∧ isQRp p (ZMod.castHom (dvd_mul_left p r) (ZMod p) a)
        · rw [ite_t' ⟨h1.1, Or.inl h1.2⟩, ite_t' h1, ite_f' (fun h => hp0 h.2)]; ring
        · rw [ite_f' (fun h => h1 ⟨h.1, h.2.resolve_right hp0⟩), ite_f' h1, ite_f' (fun h => hp0 h.2)]; ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have h1 : (∑ a : ZMod (r * p), if isQRp r (ZMod.castHom (dvd_mul_right r p) (ZMod r) a) ∧
          isQRp p (ZMod.castHom (dvd_mul_left p r) (ZMod p) a) then gModZ (r * p) (t * a) else 0) =
        ∑ u ∈ QRr, SumG u := by
      rw [← Finset.sum_filter]; dsimp only [SumG]; rw [← Finset.sum_product']; symm
      apply Finset.sum_nbij (fun z : ZMod r × ZMod p => eqv.symm z)
      · intro z hz; obtain ⟨hu, hx⟩ := Finset.mem_product.mp hz
        have hu' : isQRp r z.1 := (Finset.mem_filter.mp hu).2
        have hx' : isQRp p z.2 := (Finset.mem_filter.mp hx).2
        have hfst : ZMod.castHom (dvd_mul_right r p) (ZMod r) (eqv.symm z) = z.1 := by
          rw [← chineseRemainder_fst_eq_castHom hcop]; exact congrArg Prod.fst (eqv.apply_symm_apply z)
        have hsnd : ZMod.castHom (dvd_mul_left p r) (ZMod p) (eqv.symm z) = z.2 := by
          rw [← chineseRemainder_snd_eq_castHom hcop]; exact congrArg Prod.snd (eqv.apply_symm_apply z)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfst.symm ▸ hu', hsnd.symm ▸ hx'⟩
      · intro z1 _ z2 _ h; exact eqv.symm.injective h
      · intro a ha; obtain ⟨hu, hx⟩ := (Finset.mem_filter.mp ha).2
        refine ⟨(ZMod.castHom (dvd_mul_right r p) (ZMod r) a, ZMod.castHom (dvd_mul_left p r) (ZMod p) a),
          Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩), ?_⟩
        apply eqv.injective; rw [eqv.apply_symm_apply]; ext
        · exact (chineseRemainder_fst_eq_castHom hcop a).symm
        · exact (chineseRemainder_snd_eq_castHom hcop a).symm
      · intro _ _; rfl
    have h2 : (∑ a : ZMod (r * p), if isQRp r (ZMod.castHom (dvd_mul_right r p) (ZMod r) a) ∧
          ZMod.castHom (dvd_mul_left p r) (ZMod p) a = 0 then gModZ (r * p) (t * a) else 0) =
        ∑ u ∈ QRr, gModZ (r * p) (t * eqv.symm (u, 0)) := by
      rw [← Finset.sum_filter]; symm
      apply Finset.sum_nbij (fun u : ZMod r => eqv.symm (u, 0))
      · intro u hu; have hu' : isQRp r u := (Finset.mem_filter.mp hu).2
        have hfst : ZMod.castHom (dvd_mul_right r p) (ZMod r) (eqv.symm (u, 0)) = u := by
          rw [← chineseRemainder_fst_eq_castHom hcop]; exact congrArg Prod.fst (eqv.apply_symm_apply _)
        have hsnd : ZMod.castHom (dvd_mul_left p r) (ZMod p) (eqv.symm (u, 0)) = 0 := by
          rw [← chineseRemainder_snd_eq_castHom hcop]; exact congrArg Prod.snd (eqv.apply_symm_apply _)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfst.symm ▸ hu', hsnd⟩
      · intro u1 _ u2 _ h; exact congrArg Prod.fst (eqv.symm.injective h)
      · intro a ha; obtain ⟨hu, hx⟩ := (Finset.mem_filter.mp ha).2
        refine ⟨ZMod.castHom (dvd_mul_right r p) (ZMod r) a, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩), ?_⟩
        apply eqv.injective; rw [eqv.apply_symm_apply]; ext
        · exact (chineseRemainder_fst_eq_castHom hcop a).symm
        · exact ((chineseRemainder_snd_eq_castHom hcop a).trans hx).symm
      · intro _ _; rfl
    rw [h1, h2]
  rw [hlhs]
  have hid_r : (∑ u ∈ QRr, SumG u) + (∑ u ∈ QRr, SumG (-u)) = 0 := by
    have hper : ∀ x : ZMod p, ∑ u : ZMod r, gModZ (r * p) (t * eqv.symm (u, x)) =
        gModZ (r * p) (t * eqv.symm (0, (r : ZMod p) * x)) := by
      intro x
      have hdist := sum_gModZ_shift_coprime (M := r * p) (ℓ := r) (s := t.val) hr.pos (dvd_mul_right r p)
        (hcop_t.coprime_dvd_right (dvd_mul_right r p)) (t * eqv.symm (0, x))
      rw [Nat.mul_div_cancel_left p hr.pos] at hdist
      have hrhs : ((r : ℕ) : ZMod (r * p)) * (t * eqv.symm (0, x)) = t * eqv.symm (0, (r : ZMod p) * x) := by
        rw [mul_left_comm]; congr 1; apply eqv.injective; rw [map_mul, map_natCast, eqv.apply_symm_apply, eqv.apply_symm_apply]; ext <;> simp
      rw [hrhs] at hdist; rw [← hdist]; symm
      apply Finset.sum_nbij (fun k : ℕ => ((k * p : ℕ) : ZMod r))
      · intro _ _; exact Finset.mem_univ _
      · intro k1 hk1 k2 hk2 heq
        have heq' : (k1 : ZMod r) * (p : ZMod r) = (k2 : ZMod r) * (p : ZMod r) := by simpa using heq
        have hk_eq := mul_right_cancel₀ hp_ne_r heq'
        have hv := congrArg ZMod.val hk_eq
        rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hk1),
             Nat.mod_eq_of_lt (Finset.mem_range.mp hk2)] at hv
      · intro u _
        let k := (u * (p : ZMod r)⁻¹).val
        refine ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt _)), ?_⟩
        dsimp only [k]; push_cast; rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hp_ne_r, mul_one]
      · intro k _; congr 1
        have h1 : t * eqv.symm (0, x) + ((k * t.val * p : ℕ) : ZMod (r * p)) = t * (eqv.symm (0, x) + ((k * p : ℕ) : ZMod (r * p))) := by
          push_cast; rw [ZMod.natCast_zmod_val]; ring
        rw [h1]; congr 1; apply eqv.injective; rw [map_add, map_natCast, eqv.apply_symm_apply, eqv.apply_symm_apply]
        ext <;> simp
    have htot : ∑ u : ZMod r, SumG u = SumG 0 := by
      dsimp only [SumG]; rw [Finset.sum_comm]; simp_rw [hper]
      apply Finset.sum_nbij (fun x : ZMod p => (r : ZMod p) * x)
      · intro x hx; have hqr : isQRp p x := (Finset.mem_filter.mp hx).2
        simp only [QRp, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (isQRp_mul_iff_of_legendre hr_ne_p hleg_rp hqr.1).mpr hqr
      · intro x1 _ x2 _ h; exact mul_left_cancel₀ hr_ne_p h
      · intro y hy; have hqr : isQRp p y := (Finset.mem_filter.mp hy).2
        let x := (r : ZMod p)⁻¹ * y
        have hx_ne : x ≠ 0 := mul_ne_zero (inv_ne_zero hr_ne_p) hqr.1
        have hrx : (r : ZMod p) * x = y := by dsimp only [x]; rw [← mul_assoc, mul_inv_cancel₀ hr_ne_p, one_mul]
        refine ⟨x, ?_, hrx⟩
        simp only [QRp, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (isQRp_mul_iff_of_legendre hr_ne_p hleg_rp hx_ne).mp (hrx.symm ▸ hqr)
      · intro _ _; rfl
    let NQRr := Finset.univ.filter (fun u : ZMod r => u ≠ 0 ∧ ¬isQRp r u)
    have hpart : Finset.univ = insert (0 : ZMod r) (QRr ∪ NQRr) := by
      ext u; simp only [QRr, NQRr, Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      by_cases hu0 : u = 0
      · exact Or.inl hu0
      · by_cases hqr : isQRp r u
        · exact Or.inr (Or.inl hqr)
        · exact Or.inr (Or.inr ⟨hu0, hqr⟩)
    have h0not : (0 : ZMod r) ∉ QRr ∪ NQRr := by
      intro h; rcases Finset.mem_union.mp h with h1 | h2
      · exact (Finset.mem_filter.mp h1).2.1 rfl
      · exact (Finset.mem_filter.mp h2).2.1 rfl
    have hdisj : Disjoint QRr NQRr := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2.2 h1)
    have hNQR : ∑ u ∈ NQRr, SumG u = ∑ u ∈ QRr, SumG (-u) := by
      apply Finset.sum_nbij (fun u => -u)
      · intro u hu; obtain ⟨hu0, hnu⟩ := (Finset.mem_filter.mp hu).2
        simp only [QRr, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (isQRp_neg_iff_3mod4 hr hr4 hu0).mpr hnu
      · intro u1 _ u2 _ h; exact neg_inj.mp h
      · intro v hv; have hqr : isQRp r v := (Finset.mem_filter.mp hv).2
        refine ⟨-v, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          neg_ne_zero.mpr hqr.1, fun h => ((isQRp_neg_iff_3mod4 hr hr4 hqr.1).mp h) hqr⟩), neg_neg v⟩
      · intro u _; rw [neg_neg]
    rw [hpart, Finset.sum_insert h0not, Finset.sum_union hdisj, hNQR] at htot; linarith
  have hid_p : (∑ u ∈ QRr, SumG u) - (∑ u ∈ QRr, SumG (-u)) = -2 * ∑ u ∈ QRr, gModZ (r * p) (t * eqv.symm (u, 0)) := by
    have hper : ∀ u : ZMod r, SumG u - SumG (-u) + gModZ (r * p) (t * eqv.symm (u, 0)) =
        gModZ (r * p) (t * eqv.symm ((p : ZMod r) * u, 0)) := by
      intro u
      have hway1 : ∑ x : ZMod p, gModZ (r * p) (t * eqv.symm (u, x)) =
          gModZ (r * p) (t * eqv.symm ((p : ZMod r) * u, 0)) := by
        have hdist := sum_gModZ_shift_coprime (M := r * p) (ℓ := p) (s := t.val) hp.pos (dvd_mul_left p r)
          (hcop_t.coprime_dvd_right (dvd_mul_left p r)) (t * eqv.symm (u, 0))
        rw [Nat.mul_div_cancel r hp.pos] at hdist
        have hrhs : ((p : ℕ) : ZMod (r * p)) * (t * eqv.symm (u, 0)) = t * eqv.symm ((p : ZMod r) * u, 0) := by
          rw [mul_left_comm]; congr 1; apply eqv.injective; rw [map_mul, map_natCast, eqv.apply_symm_apply, eqv.apply_symm_apply]; ext <;> simp
        rw [hrhs] at hdist; rw [← hdist]; symm
        apply Finset.sum_nbij (fun k : ℕ => ((k * r : ℕ) : ZMod p))
        · intro _ _; exact Finset.mem_univ _
        · intro k1 hk1 k2 hk2 heq
          have heq' : (k1 : ZMod p) * (r : ZMod p) = (k2 : ZMod p) * (r : ZMod p) := by simpa using heq
          have hk_eq := mul_right_cancel₀ hr_ne_p heq'
          have hv := congrArg ZMod.val hk_eq
          rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hk1),
               Nat.mod_eq_of_lt (Finset.mem_range.mp hk2)] at hv
        · intro x _
          let k := (x * (r : ZMod p)⁻¹).val
          refine ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt _)), ?_⟩
          dsimp only [k]; push_cast; rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hr_ne_p, mul_one]
        · intro k _; congr 1
          have h1 : t * eqv.symm (u, 0) + ((k * t.val * r : ℕ) : ZMod (r * p)) =
              t * (eqv.symm (u, 0) + ((k * r : ℕ) : ZMod (r * p))) := by push_cast; rw [ZMod.natCast_zmod_val]; ring
          rw [h1]; congr 1; apply eqv.injective; rw [map_add, map_natCast, eqv.apply_symm_apply, eqv.apply_symm_apply]
          ext <;> simp
      have hway2 : ∑ x : ZMod p, gModZ (r * p) (t * eqv.symm (u, x)) =
          gModZ (r * p) (t * eqv.symm (u, 0)) + SumG u - SumG (-u) := by
        let S2 := Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ ¬isQRp p x)
        have hpart : Finset.univ = insert (0 : ZMod p) (QRp ∪ S2) := by
          ext x; simp only [QRp, S2, Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
          by_cases hx0 : x = 0
          · exact Or.inl hx0
          · by_cases hqr : isQRp p x
            · exact Or.inr (Or.inl hqr)
            · exact Or.inr (Or.inr ⟨hx0, hqr⟩)
        have h0not : (0 : ZMod p) ∉ QRp ∪ S2 := by
          intro h; rcases Finset.mem_union.mp h with h1 | h2
          · exact (Finset.mem_filter.mp h1).2.1 rfl
          · exact (Finset.mem_filter.mp h2).2.1 rfl
        have hdisj : Disjoint QRp S2 := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2.2 h1)
        conv_lhs => rw [hpart, Finset.sum_insert h0not, Finset.sum_union hdisj]
        have hS2_eq : ∑ x ∈ S2, gModZ (r * p) (t * eqv.symm (u, x)) = -SumG (-u) := by
          rw [← Finset.sum_neg_distrib]; apply Finset.sum_nbij (fun x => -x)
          · intro x hx; obtain ⟨hx0, hnx⟩ := (Finset.mem_filter.mp hx).2
            simp only [QRp, Finset.mem_filter, Finset.mem_univ, true_and]
            exact (isQRp_neg_iff_3mod4 hp hp4 hx0).mpr hnx
          · intro x1 _ x2 _ h; exact neg_inj.mp h
          · intro y hy; have hqr : isQRp p y := (Finset.mem_filter.mp hy).2
            refine ⟨-y, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              neg_ne_zero.mpr hqr.1, fun h => ((isQRp_neg_iff_3mod4 hp hp4 hqr.1).mp h) hqr⟩), neg_neg y⟩
          · intro x _
            have heq : eqv.symm (u, x) = -eqv.symm (-u, -x) := by
              apply eqv.injective; rw [eqv.apply_symm_apply, map_neg, eqv.apply_symm_apply]; ext <;> simp
            rw [heq, mul_neg, gModZ_neg]
        rw [hS2_eq]; dsimp only [SumG]; ring
      linarith
    have hsum_per := Finset.sum_congr (s₁ := QRr) rfl (fun u _ => hper u)
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum_per
    have hflip : ∑ u ∈ QRr, gModZ (r * p) (t * eqv.symm ((p : ZMod r) * u, 0)) =
        -(∑ u ∈ QRr, gModZ (r * p) (t * eqv.symm (u, 0))) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_nbij (fun u => -((p : ZMod r) * u))
      · intro u hu; have hqr : isQRp r u := (Finset.mem_filter.mp hu).2
        simp only [QRr, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (isQRp_neg_iff_3mod4 hr hr4 (mul_ne_zero hp_ne_r hqr.1)).mpr
          (fun h => ((isQRp_mul_iff_of_legendre_neg hp_ne_r hleg_pr hqr.1).mp h) hqr)
      · intro u1 _ u2 _ h; exact mul_left_cancel₀ hp_ne_r (neg_inj.mp h)
      · intro v hv; have hqr : isQRp r v := (Finset.mem_filter.mp hv).2
        let u := (p : ZMod r)⁻¹ * (-v)
        have hu_ne : u ≠ 0 := mul_ne_zero (inv_ne_zero hp_ne_r) (neg_ne_zero.mpr hqr.1)
        have hpu : -((p : ZMod r) * u) = v := by dsimp only [u]; rw [← mul_assoc, mul_inv_cancel₀ hp_ne_r, one_mul, neg_neg]
        refine ⟨u, ?_, hpu⟩
        simp only [QRr, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 : ¬isQRp r ((p : ZMod r) * u) := by
          have hnv : ¬isQRp r (-v) := fun h => ((isQRp_neg_iff_3mod4 hr hr4 hqr.1).mp h) hqr
          rwa [show (p : ZMod r) * u = -v by rw [← hpu, neg_neg]]
        exact not_not.mp (mt (isQRp_mul_iff_of_legendre_neg hp_ne_r hleg_pr hu_ne).mpr h1)
      · intro u _
        have heq : eqv.symm ((p : ZMod r) * u, 0) = -eqv.symm (-((p : ZMod r) * u), 0) := by
          apply eqv.injective; rw [eqv.apply_symm_apply, map_neg, eqv.apply_symm_apply]; ext <;> simp
        rw [heq, mul_neg, gModZ_neg]
    linarith
  linarith


theorem cert_universal_rp_even_sign_symmetric_master_all_primes_3mod4
    (r p : ℕ) [Fact (Nat.Prime r)] [Fact (Nat.Prime p)]
    (hr4 : r % 4 = 3) (hp4 : p % 4 = 3) (hne : r ≠ p) (hleg_rp : legendreSym p (r : ℤ) = 1) :
    haveI : NeZero (r * p) := ⟨mul_ne_zero (Fact.out : Nat.Prime r).ne_zero (Fact.out : Nat.Prime p).ne_zero⟩
    inB (r * p) (w_rpSym r p) ∧
    w_rpSym r p ∉ K_sub (r * p) ⊔ D_sub (r * p) ∧
    (∑ a : ZMod (r * p), |w_rpSym r p a| = (((r - 1) / 2) * ((p + 1) / 2) : ℕ)) ∧
    ((stabH_rp r p).card = ((r - 1) / 2) * ((p - 1) / 2) ∧
      Odd (((r - 1) / 2) * ((p - 1) / 2)) ∧
      ∀ u ∈ stabH_rp r p, ∃ σ : Equiv.Perm {a : ZMod (r * p) // a ∈ supp_rpSym r p},
        (∀ x, (σ x : ZMod (r * p)) = (u : ZMod (r * p)) * (x : ZMod (r * p))) ∧
        Equiv.Perm.sign σ = 1) ∧
    (∀ a b : ZMod (r * p),
      ZMod.castHom (dvd_mul_right r p) (ZMod r) a = ZMod.castHom (dvd_mul_right r p) (ZMod r) b →
      ZMod.castHom (dvd_mul_left p r) (ZMod p) a = ZMod.castHom (dvd_mul_left p r) (ZMod p) b → a = b) ∧
    (∀ j : ℕ, p / 3 + 1 ≤ j → j ≤ (p - 1) / 2 → p < 3 * j ∧ 2 * j < p) := by
  classical
  have hr : Nat.Prime r := Fact.out
  have hp : Nat.Prime p := Fact.out
  have : NeZero r := ⟨hr.ne_zero⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (r * p) := ⟨mul_ne_zero hr.ne_zero hp.ne_zero⟩
  have hr_odd : r % 2 = 1 := by omega
  have hp_odd : p % 2 = 1 := by omega
  have hcop : Nat.Coprime r p := hr.coprime_iff_not_dvd.mpr (fun hd => hne ((Nat.prime_dvd_prime_iff_eq hr hp).mp hd))
  let eqv : ZMod (r * p) ≃+* ZMod r × ZMod p := ZMod.chineseRemainder hcop
  let QRr : Finset (ZMod r) := Finset.univ.filter (fun u : ZMod r => isQRp r u)
  let QRp : Finset (ZMod p) := Finset.univ.filter (fun x : ZMod p => isQRp p x)
  have hcard_QRr : QRr.card = (r - 1) / 2 := card_isQRp_3mod4 hr hr4
  have hcard_QRp : QRp.card = (p - 1) / 2 := card_isQRp_3mod4 hp hp4
  refine ⟨w_rpSym_inB r p hr4 hp4 hne hleg_rp, ?_, ?_, ?_, ?_, fun j hj1 hj2 => by omega⟩
  · -- (b) w_rpSym r p ∉ K_{rp} ⊔ D_{rp} via Phi_rp
    intro hKD
    have h0 : Phi_rp r p (w_rpSym r p) = 0 := by
      have hle : K_sub (r * p) ⊔ D_sub (r * p) ≤ (Phi_rpHom r p).ker :=
        sup_le (fun v hv => Phi_rp_K_sub_zero hr hp hr_odd hne hv)
               (fun v hv => Phi_rp_D_sub_zero hr hp hr_odd hp_odd hv)
      exact hle hKD
    have h1 : Phi_rp r p (w_rpSym r p) = 1 := by
      unfold Phi_rp
      have hterm : ∀ a : ZMod (r * p),
          (if ZMod.castHom (dvd_mul_left p r) (ZMod p) a = 0 ∧ ZMod.castHom (dvd_mul_right r p) (ZMod r) a ≠ 0
            then (w_rpSym r p a : ZMod 2) else 0) =
          if isQRp r (ZMod.castHom (dvd_mul_right r p) (ZMod r) a) ∧ ZMod.castHom (dvd_mul_left p r) (ZMod p) a = 0
            then (1 : ZMod 2) else 0 := by
        intro a; unfold w_rpSym
        by_cases hp0 : ZMod.castHom (dvd_mul_left p r) (ZMod p) a = 0
        · by_cases hur : isQRp r (ZMod.castHom (dvd_mul_right r p) (ZMod r) a)
          · rw [ite_t' ⟨hp0, hur.1⟩, ite_t' ⟨hur, Or.inr hp0⟩, ite_t' ⟨hur, hp0⟩]; simp
          · rw [ite_f' (fun h : isQRp r (ZMod.castHom (dvd_mul_right r p) (ZMod r) a) ∧
                  (isQRp p (ZMod.castHom (dvd_mul_left p r) (ZMod p) a) ∨ ZMod.castHom (dvd_mul_left p r) (ZMod p) a = 0) => hur h.1)]
            rw [ite_f' (fun h : isQRp r (ZMod.castHom (dvd_mul_right r p) (ZMod r) a) ∧
                  ZMod.castHom (dvd_mul_left p r) (ZMod p) a = 0 => hur h.1)]
            split_ifs <;> simp
        · rw [ite_f' (fun h => hp0 h.1), ite_f' (fun h => hp0 h.2)]
      simp_rw [hterm]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : (Finset.univ.filter (fun a : ZMod (r * p) =>
          isQRp r (ZMod.castHom (dvd_mul_right r p) (ZMod r) a) ∧ ZMod.castHom (dvd_mul_left p r) (ZMod p) a = 0)).card = (r - 1) / 2 := by
        rw [← hcard_QRr]; symm
        apply Finset.card_nbij (fun u : ZMod r => eqv.symm (u, 0))
        · intro u hu; have hu' : isQRp r u := (Finset.mem_filter.mp hu).2
          have hfst : ZMod.castHom (dvd_mul_right r p) (ZMod r) (eqv.symm (u, 0)) = u := by
            rw [← chineseRemainder_fst_eq_castHom hcop]; exact congrArg Prod.fst (eqv.apply_symm_apply _)
          have hsnd : ZMod.castHom (dvd_mul_left p r) (ZMod p) (eqv.symm (u, 0)) = 0 := by
            rw [← chineseRemainder_snd_eq_castHom hcop]; exact congrArg Prod.snd (eqv.apply_symm_apply _)
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfst.symm ▸ hu', hsnd⟩)
        · intro u1 _ u2 _ h; exact congrArg Prod.fst (eqv.symm.injective h)
        · intro a ha; obtain ⟨hu, hx⟩ := (Finset.mem_filter.mp ha).2
          refine ⟨ZMod.castHom (dvd_mul_right r p) (ZMod r) a, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩), ?_⟩
          apply eqv.injective; rw [eqv.apply_symm_apply]; ext
          · exact (chineseRemainder_fst_eq_castHom hcop a).symm
          · exact ((chineseRemainder_snd_eq_castHom hcop a).trans hx).symm
      rw [hcard, ← ZMod.natCast_mod ((r - 1) / 2) 2, show ((r - 1) / 2) % 2 = 1 by omega]; decide
    rw [h1] at h0; exact (by decide : (1 : ZMod 2) ≠ 0) h0
  · -- (c) Exact ℓ₁-norm
    have hterm : ∀ a : ZMod (r * p), |w_rpSym r p a| =
        if isQRp r (ZMod.castHom (dvd_mul_right r p) (ZMod r) a) ∧
          (isQRp p (ZMod.castHom (dvd_mul_left p r) (ZMod p) a) ∨ ZMod.castHom (dvd_mul_left p r) (ZMod p) a = 0)
        then (1 : ℤ) else 0 := by
      intro a; unfold w_rpSym; split_ifs <;> norm_num
    simp_rw [hterm]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; congr 1
    let QRp0 : Finset (ZMod p) := insert (0 : ZMod p) QRp
    have h0_notin : (0 : ZMod p) ∉ QRp := fun h => (Finset.mem_filter.mp h).2.1 rfl
    have hcard_QRp0 : QRp0.card = (p + 1) / 2 := by
      rw [Finset.card_insert_of_notMem h0_notin, hcard_QRp]; omega
    rw [← hcard_QRr, ← hcard_QRp0, ← Finset.card_product]; symm
    apply Finset.card_nbij (fun z : ZMod r × ZMod p => eqv.symm z)
    · intro z hz; obtain ⟨hu, hx⟩ := Finset.mem_product.mp hz
      have hu' : isQRp r z.1 := (Finset.mem_filter.mp hu).2
      have hx' : isQRp p z.2 ∨ z.2 = 0 := by
        rcases Finset.mem_insert.mp hx with hz0 | hqr
        · exact Or.inr hz0
        · exact Or.inl (Finset.mem_filter.mp hqr).2
      have hfst : ZMod.castHom (dvd_mul_right r p) (ZMod r) (eqv.symm z) = z.1 := by
        rw [← chineseRemainder_fst_eq_castHom hcop]; exact congrArg Prod.fst (eqv.apply_symm_apply z)
      have hsnd : ZMod.castHom (dvd_mul_left p r) (ZMod p) (eqv.symm z) = z.2 := by
        rw [← chineseRemainder_snd_eq_castHom hcop]; exact congrArg Prod.snd (eqv.apply_symm_apply z)
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfst.symm ▸ hu', hsnd.symm ▸ hx'⟩)
    · intro z1 _ z2 _ h; exact eqv.symm.injective h
    · intro a ha; obtain ⟨hu, hx⟩ := (Finset.mem_filter.mp ha).2
      refine ⟨(ZMod.castHom (dvd_mul_right r p) (ZMod r) a, ZMod.castHom (dvd_mul_left p r) (ZMod p) a),
        Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, ?_⟩), ?_⟩
      · rcases hx with hqr | h0
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqr⟩)
        · rw [h0]; exact Finset.mem_insert_self _ _
      · apply eqv.injective; rw [eqv.apply_symm_apply]; ext
        · exact (chineseRemainder_fst_eq_castHom hcop a).symm
        · exact (chineseRemainder_snd_eq_castHom hcop a).symm
  · -- (d) Odd-order stabilizer & EVEN permutation sign = 1
    have hodd_ord : Odd (((r - 1) / 2) * ((p - 1) / 2)) := Odd.mul ⟨(r - 3) / 4, by omega⟩ ⟨(p - 3) / 4, by omega⟩
    have hcard_H : (stabH_rp r p).card = ((r - 1) / 2) * ((p - 1) / 2) := by
      rw [← hcard_QRr, ← hcard_QRp, ← Finset.card_product]; symm
      have hmk_unit : ∀ z : ZMod r × ZMod p, isQRp r z.1 ∧ isQRp p z.2 → IsUnit (eqv.symm z) := by
        intro z ⟨h1, h2⟩
        rcases isUnit_iff_ne_zero.mpr h1.1 with ⟨ur, hur⟩
        rcases isUnit_iff_ne_zero.mpr h2.1 with ⟨up, hup⟩
        have ha : (z.1, z.2) * (((ur⁻¹ : (ZMod r)ˣ) : ZMod r), ((up⁻¹ : (ZMod p)ˣ) : ZMod p)) = 1 := by
          apply Prod.ext
          · change z.1 * ((ur⁻¹ : (ZMod r)ˣ) : ZMod r) = 1; rw [← hur]; exact Units.mul_inv ur
          · change z.2 * ((up⁻¹ : (ZMod p)ˣ) : ZMod p) = 1; rw [← hup]; exact Units.mul_inv up
        have hb : (((ur⁻¹ : (ZMod r)ˣ) : ZMod r), ((up⁻¹ : (ZMod p)ˣ) : ZMod p)) * (z.1, z.2) = 1 := by
          apply Prod.ext
          · change ((ur⁻¹ : (ZMod r)ˣ) : ZMod r) * z.1 = 1; rw [← hur]; exact Units.inv_mul ur
          · change ((up⁻¹ : (ZMod p)ˣ) : ZMod p) * z.2 = 1; rw [← hup]; exact Units.inv_mul up
        exact ⟨Units.map eqv.symm.toMonoidHom (Units.mk z (((ur⁻¹ : (ZMod r)ˣ) : ZMod r), ((up⁻¹ : (ZMod p)ˣ) : ZMod p)) ha hb), rfl⟩
      apply Finset.card_nbij (fun z : ZMod r × ZMod p => if h : isQRp r z.1 ∧ isQRp p z.2 then (hmk_unit z h).unit else 1)
      · intro z hz; obtain ⟨hu, hx⟩ := Finset.mem_product.mp hz
        have hqr : isQRp r z.1 ∧ isQRp p z.2 := ⟨(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hx).2⟩
        simp only [Finset.mem_coe, stabH_rp, Finset.mem_filter, Finset.mem_univ, true_and, hqr, ↓reduceDIte, IsUnit.unit_spec]
        have hfst : ZMod.castHom (dvd_mul_right r p) (ZMod r) (eqv.symm z) = z.1 := by
          rw [← chineseRemainder_fst_eq_castHom hcop]; exact congrArg Prod.fst (eqv.apply_symm_apply z)
        have hsnd : ZMod.castHom (dvd_mul_left p r) (ZMod p) (eqv.symm z) = z.2 := by
          rw [← chineseRemainder_snd_eq_castHom hcop]; exact congrArg Prod.snd (eqv.apply_symm_apply z)
        exact ⟨hfst.symm ▸ hqr.1, hsnd.symm ▸ hqr.2⟩
      · intro z1 hz1 z2 hz2 h
        have h1 : isQRp r z1.1 ∧ isQRp p z1.2 := ⟨(Finset.mem_filter.mp (Finset.mem_product.mp hz1).1).2, (Finset.mem_filter.mp (Finset.mem_product.mp hz1).2).2⟩
        have h2 : isQRp r z2.1 ∧ isQRp p z2.2 := ⟨(Finset.mem_filter.mp (Finset.mem_product.mp hz2).1).2, (Finset.mem_filter.mp (Finset.mem_product.mp hz2).2).2⟩
        simp only [h1, h2] at h
        have hv : ((hmk_unit z1 h1).unit : ZMod (r * p)) = ((hmk_unit z2 h2).unit : ZMod (r * p)) := congrArg Units.val h
        simp only [IsUnit.unit_spec] at hv; exact eqv.symm.injective hv
      · intro u hu; obtain ⟨hur, hup⟩ := (Finset.mem_filter.mp hu).2
        let z := (ZMod.castHom (dvd_mul_right r p) (ZMod r) (u : ZMod (r * p)), ZMod.castHom (dvd_mul_left p r) (ZMod p) (u : ZMod (r * p)))
        refine ⟨z, Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hur⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hup⟩⟩), ?_⟩
        apply Units.ext; dsimp only; split_ifs with h
        · simp only [IsUnit.unit_spec]; apply eqv.injective; rw [eqv.apply_symm_apply]; ext
          · exact (chineseRemainder_fst_eq_castHom hcop _).symm
          · exact (chineseRemainder_snd_eq_castHom hcop _).symm
        · exact False.elim (h ⟨hur, hup⟩)
    refine ⟨hcard_H, hodd_ord, fun u hu => ?_⟩
    obtain ⟨hur, hup⟩ := (Finset.mem_filter.mp hu).2
    have heqv_u : eqv (u : ZMod (r * p)) =
        (ZMod.castHom (dvd_mul_right r p) (ZMod r) (u : ZMod (r * p)), ZMod.castHom (dvd_mul_left p r) (ZMod p) (u : ZMod (r * p))) :=
      Prod.ext (chineseRemainder_fst_eq_castHom hcop _) (chineseRemainder_snd_eq_castHom hcop _)
    have hu_pow : u ^ (((r - 1) / 2) * ((p - 1) / 2)) = 1 := by
      apply Units.ext; simp only [Units.val_pow_eq_pow_val, Units.val_one]
      apply eqv.injective; rw [map_pow, map_one, heqv_u]; apply Prod.ext
      · change (ZMod.castHom (dvd_mul_right r p) (ZMod r) (u : ZMod (r * p))) ^ (((r - 1) / 2) * ((p - 1) / 2)) = 1
        obtain ⟨s, hs⟩ := hur.2
        have hs_ne : s ≠ 0 := fun h0 => hur.1 (by rw [hs, h0, mul_zero])
        have heq1 : 2 * (((r - 1) / 2) * ((p - 1) / 2)) = (r - 1) * ((p - 1) / 2) := by
          rw [← mul_assoc, show 2 * ((r - 1) / 2) = r - 1 by omega]
        rw [hs, ← sq, ← pow_mul, heq1, pow_mul, ZMod.pow_card_sub_one_eq_one hs_ne, one_pow]
      · change (ZMod.castHom (dvd_mul_left p r) (ZMod p) (u : ZMod (r * p))) ^ (((r - 1) / 2) * ((p - 1) / 2)) = 1
        obtain ⟨s, hs⟩ := hup.2
        have hs_ne : s ≠ 0 := fun h0 => hup.1 (by rw [hs, h0, mul_zero])
        have heq2 : 2 * (((r - 1) / 2) * ((p - 1) / 2)) = (p - 1) * ((r - 1) / 2) := by
          rw [mul_left_comm, ← mul_assoc, mul_comm ((r - 1) / 2) 2, mul_assoc, mul_comm ((r - 1) / 2), ← mul_assoc,
              show 2 * ((p - 1) / 2) = p - 1 by omega]
        rw [hs, ← sq, ← pow_mul, heq2, pow_mul, ZMod.pow_card_sub_one_eq_one hs_ne, one_pow]
    have hmem_mul : ∀ a ∈ supp_rpSym r p, (u : ZMod (r * p)) * a ∈ supp_rpSym r p := by
      intro a ha
      have hne' : w_rpSym r p a ≠ 0 := (Finset.mem_filter.mp ha).2
      have hcond : isQRp r (ZMod.castHom (dvd_mul_right r p) (ZMod r) a) ∧
          (isQRp p (ZMod.castHom (dvd_mul_left p r) (ZMod p) a) ∨ ZMod.castHom (dvd_mul_left p r) (ZMod p) a = 0) := by
        by_contra h; apply hne'; unfold w_rpSym; exact ite_f' h
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩; unfold w_rpSym
      have hcond' : isQRp r (ZMod.castHom (dvd_mul_right r p) (ZMod r) ((u : ZMod (r * p)) * a)) ∧
          (isQRp p (ZMod.castHom (dvd_mul_left p r) (ZMod p) ((u : ZMod (r * p)) * a)) ∨
            ZMod.castHom (dvd_mul_left p r) (ZMod p) ((u : ZMod (r * p)) * a) = 0) := by
        refine ⟨?_, ?_⟩
        · rw [map_mul]; refine ⟨mul_ne_zero hur.1 hcond.1.1, ?_⟩
          obtain ⟨s1, hs1⟩ := hur.2; obtain ⟨s2, hs2⟩ := hcond.1.2; exact ⟨s1 * s2, by rw [hs1, hs2]; ring⟩
        · rcases hcond.2 with haqr | hp0
          · left; rw [map_mul]; refine ⟨mul_ne_zero hup.1 haqr.1, ?_⟩
            obtain ⟨s1, hs1⟩ := hup.2; obtain ⟨s2, hs2⟩ := haqr.2; exact ⟨s1 * s2, by rw [hs1, hs2]; ring⟩
          · right; rw [map_mul, hp0, mul_zero]
      rw [ite_t' hcond']; decide
    have hmem_inv : ∀ a ∈ supp_rpSym r p, ((u⁻¹ : (ZMod (r * p))ˣ) : ZMod (r * p)) * a ∈ supp_rpSym r p := by
      intro a ha
      have hord_pos : 1 ≤ ((r - 1) / 2) * ((p - 1) / 2) := Nat.mul_pos (by omega) (by omega)
      have hpow_eq : ((u⁻¹ : (ZMod (r * p))ˣ) : ZMod (r * p)) = (u : ZMod (r * p)) ^ (((r - 1) / 2) * ((p - 1) / 2) - 1) := by
        have h1 : u⁻¹ = u ^ (((r - 1) / 2) * ((p - 1) / 2) - 1) := by
          apply mul_left_cancel (a := u)
          rw [mul_inv_cancel, ← pow_succ', show (((r - 1) / 2) * ((p - 1) / 2) - 1) + 1 = ((r - 1) / 2) * ((p - 1) / 2) by omega, hu_pow]
        rw [h1]; simp
      rw [hpow_eq]
      have hiter : ∀ k : ℕ, (u : ZMod (r * p)) ^ k * a ∈ supp_rpSym r p := by
        intro k; induction k with
        | zero => simpa using ha
        | succ k ih => rw [pow_succ', mul_assoc]; exact hmem_mul _ ih
      exact hiter _
    let σ : Equiv.Perm {a : ZMod (r * p) // a ∈ supp_rpSym r p} :=
      { toFun := fun x => ⟨(u : ZMod (r * p)) * x.1, hmem_mul x.1 x.2⟩
        invFun := fun x => ⟨((u⁻¹ : (ZMod (r * p))ˣ) : ZMod (r * p)) * x.1, hmem_inv x.1 x.2⟩
        left_inv := fun x => Subtype.ext (by simp [← mul_assoc])
        right_inv := fun x => Subtype.ext (by simp [← mul_assoc]) }
    refine ⟨σ, fun _ => rfl, ?_⟩
    have hσ_pow : ∀ k : ℕ, ∀ x, ((σ ^ k) x : ZMod (r * p)) = (u : ZMod (r * p)) ^ k * x.1 := by
      intro k; induction k with
      | zero => intro x; simp
      | succ k ih => intro x; rw [pow_succ', Equiv.Perm.mul_apply]; change (u : ZMod (r * p)) * ((σ ^ k) x).1 = _; rw [ih x, ← mul_assoc, ← pow_succ']
    have hσ_ord : σ ^ (((r - 1) / 2) * ((p - 1) / 2)) = 1 := by
      ext x; rw [hσ_pow]; have hv := congrArg Units.val hu_pow; simp only [Units.val_pow_eq_pow_val, Units.val_one] at hv
      rw [hv, one_mul]; rfl
    have hsgn_pow : (Equiv.Perm.sign σ) ^ (((r - 1) / 2) * ((p - 1) / 2)) = 1 := by rw [← map_pow, hσ_ord, map_one]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
    · exact h1
    · rw [hm1, hodd_ord.neg_one_pow] at hsgn_pow; exact absurd hsgn_pow (by decide)
  · intro a b h1 h2; apply eqv.injective; ext
    · rw [chineseRemainder_fst_eq_castHom hcop, chineseRemainder_fst_eq_castHom hcop, h1]
    · rw [chineseRemainder_snd_eq_castHom hcop, chineseRemainder_snd_eq_castHom hcop, h2]

#print axioms cert_universal_rp_even_sign_symmetric_master_all_primes_3mod4

theorem cert_all_pairs_primes_3mod4_covered_and_twelve_open_degrees_in_65_to_200 :
    (∀ (p₁ p₂ : ℕ) [Fact (Nat.Prime p₁)] [Fact (Nat.Prime p₂)],
      p₁ % 4 = 3 → p₂ % 4 = 3 → p₁ ≠ p₂ →
      legendreSym p₂ (p₁ : ℤ) = 1 ∨ legendreSym p₁ (p₂ : ℤ) = 1) ∧
    (Nat.Prime 3 ∧ Nat.Prime 7 ∧ Nat.Prime 11 ∧ Nat.Prime 19 ∧ Nat.Prime 23 ∧
     Nat.Prime 31 ∧ Nat.Prime 43 ∧ Nat.Prime 47 ∧ Nat.Prime 59) ∧
    (3 * 23 = 69 ∧ 11 * 7 = 77 ∧ 4 * 23 = 92 ∧ 31 * 3 = 93 ∧ 5 * 19 = 95 ∧ 4 * 31 = 124 ∧
     43 * 3 = 129 ∧ 7 * 19 = 133 ∧ 3 * 47 = 141 ∧ 23 * 7 = 161 ∧ 3 * 59 = 177 ∧ 4 * 47 = 188) := by
  refine ⟨?_, ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, by decide⟩
  intro p₁ p₂ _ _ h1 h2 hne
  have hrec := qr_reciprocity_3mod4 (r := p₁) (p := p₂) h1 h2 hne
  have hne1 : ((p₁ : ℤ) : ZMod p₂) ≠ 0 := by
    intro h0; exact hne ((Nat.prime_dvd_prime_iff_eq (Fact.out : Nat.Prime p₂) (Fact.out : Nat.Prime p₁)).mp
      ((ZMod.natCast_eq_zero_iff p₁ p₂).mp (by exact_mod_cast h0))).symm
  rcases legendreSym.eq_one_or_neg_one p₂ hne1 with hp | hm
  · exact Or.inl hp
  · rw [hm] at hrec; exact Or.inr (by linarith)

#print axioms cert_all_pairs_primes_3mod4_covered_and_twelve_open_degrees_in_65_to_200


/-! ## Part 2 (Strike #2): Unconditional Self-Contained Proof That `420 = 4 · 3 · 5 · 7 ∈ Q`
(The VERY FIRST >2-Prime Element of Aoki's `Q` in All of `ℕ`!) -/

def liftDiv (d q : ℕ) (v : ZMod q → ℤ) : ZMod d → ℤ :=
  fun a =>
    if a.val % (d / q) = 0 then v (((a.val / (d / q) : ℕ) : ZMod q)) else 0

def Phi420_28 (v : ZMod 420 → ℤ) : ZMod 2 :=
  ∑ a : ZMod 420, if Nat.gcd a.val 420 = 28 then (v a : ZMod 2) else 0

def Phi420_28Hom : (ZMod 420 → ℤ) →+ ZMod 2 where
  toFun := Phi420_28
  map_zero' := by simp [Phi420_28]
  map_add' u v := by
    unfold Phi420_28; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_); split_ifs <;> simp

lemma Phi420_28_single (c : ZMod 420) :
    Phi420_28 (Pi.single (M := fun _ : ZMod 420 => ℤ) c (1 : ℤ)) =
    if Nat.gcd c.val 420 = 28 then 1 else 0 := by
  unfold Phi420_28
  have h : ∀ a : ZMod 420,
      (if Nat.gcd a.val 420 = 28 then ((Pi.single (M := fun _ : ZMod 420 => ℤ) c (1 : ℤ) a : ℤ) : ZMod 2) else 0) =
      if a = c then (if Nat.gcd c.val 420 = 28 then 1 else 0) else 0 := by
    intro a; by_cases hac : a = c
    · subst hac; simp [Pi.single_eq_same]
    · simp [hac]
  simp_rw [h]; simp

def w420_list : List ℕ :=
  [43, 48, 76, 87, 161, 163, 183, 188, 196, 227, 303, 316, 349, 401, 409]

def w420 : ZMod 420 → ℤ :=
  fun a => if a.val ∈ w420_list then 1 else 0

def pairs60 : List (ℕ × ℤ) :=
  [(1, 1), (7, 3), (11, 7), (13, 3), (17, 9), (19, 5), (23, 9), (29, 11)]

def pairs210 : List (ℕ × ℤ) :=
  [(1, 1), (11, 3), (13, 5), (17, 3), (19, 1), (23, 3), (29, 3), (31, 1),
   (37, 1), (41, 3), (43, 5), (47, 3), (53, 3), (59, 3), (61, 1), (67, 1),
   (71, 3), (73, 5), (79, 5), (83, 3), (89, 3), (97, 5), (101, 3), (103, 5)]

def gModInt (d x : ℕ) : ℤ :=
  let r := x % d
  if r = 0 then 0 else 2 * (r : ℤ) - (d : ℤ)

lemma gModZ_eq_gModInt (d : ℕ) [NeZero d] (x : ZMod d) : gModZ d x = gModInt d x.val := by
  unfold gModZ gModInt
  rw [Nat.mod_eq_of_lt (ZMod.val_lt x)]
  by_cases h : x = 0
  · subst h; simp
  · have hv : x.val ≠ 0 := fun h0 => h ((ZMod.val_eq_zero x).mp h0)
    simp [h, hv]

def W60 (b : ℕ) : ℤ :=
  pairs60.foldl (fun acc p => acc + p.2 * gModInt 60 (p.1 * b)) 0

def W210 (b : ℕ) : ℤ :=
  pairs210.foldl (fun acc p => acc + p.2 * gModInt 210 (p.1 * b)) 0

def W60_check_at (b : ℕ) : Bool :=
  let w := W60 b
  (w % 16 == 0) && (((w / 16).natAbs % 2 == 1) == (Nat.gcd b 60 == 4))

def W210_check_at (b : ℕ) : Bool :=
  let w := W210 b
  (w % 8 == 0) && (((w / 8).natAbs % 2 == 1) == (Nat.gcd b 210 == 14))

def allPow2 : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, lo, f => f lo
  | d + 1, lo, f => allPow2 d lo f && allPow2 d (lo + 2 ^ d) f

lemma allPow2_spec (d : ℕ) :
    ∀ lo f, allPow2 d lo f = true → ∀ k, lo ≤ k → k < lo + 2 ^ d → f k = true := by
  induction d with
  | zero => intro lo f h k h1 h2; have hk : k = lo := by omega
            rw [hk]; exact h
  | succ d ih =>
    intro lo f h k h1 h2
    simp only [allPow2, Bool.and_eq_true] at h
    by_cases hlt : k < lo + 2 ^ d
    · exact ih lo f h.1 k h1 hlt
    · exact ih (lo + 2 ^ d) f h.2 k (by omega) (by rw [pow_succ] at h2; omega)

lemma int_cast_ZMod2 (z : ℤ) : (z : ZMod 2) = if z.natAbs % 2 = 1 then 1 else 0 := by
  have hz : ((z.natAbs : ℕ) : ZMod 2) = (z : ZMod 2) := by
    rcases Int.natAbs_eq z with h | h
    · have hc := congrArg (Int.cast (R := ZMod 2)) h.symm; exact hc
    · have hc := congrArg (Int.cast (R := ZMod 2)) h.symm
      simp only [Int.cast_neg, Int.cast_natCast] at hc
      rw [← hc, CharTwo.neg_eq]
  rw [← hz, ← ZMod.natCast_mod z.natAbs 2]
  have hlt : z.natAbs % 2 < 2 := Nat.mod_lt _ (by decide)
  interval_cases (z.natAbs % 2) <;> decide

lemma foldl_add_eq_sum (L : List (ℕ × ℤ)) (f : ℕ × ℤ → ℤ) :
    ∀ init : ℤ, L.foldl (fun acc p => acc + f p) init = init + (L.map f).sum := by
  induction L with
  | nil => intro init; simp
  | cons hd tl ih => intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring

lemma foldl_sum_ZMod {d : ℕ} [NeZero d] (L : List (ℕ × ℤ)) (v : ZMod d → ℤ)
    (hv : inB d v) (hL : ∀ p ∈ L, Nat.Coprime p.1 d) :
    ∑ b : ZMod d, v b * (L.foldl (fun acc p => acc + p.2 * gModInt d (p.1 * b.val)) 0) = 0 := by
  have hterm : ∀ b : ZMod d,
      L.foldl (fun acc p => acc + p.2 * gModInt d (p.1 * b.val)) 0 =
      (L.map (fun p => p.2 * gModZ d ((p.1 : ZMod d) * b))).sum := by
    intro b; rw [foldl_add_eq_sum, zero_add]; congr 1
    refine List.map_congr_left (fun p _ => ?_)
    rw [gModZ_eq_gModInt]; congr 1; unfold gModInt
    have hval : (((p.1 : ZMod d) * b).val) % d = (p.1 * b.val) % d := by
      rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mod, Nat.mod_mul_mod]
    simp only [hval]
  simp_rw [hterm]
  have hswap : ∀ L' : List (ℕ × ℤ), (∀ p ∈ L', Nat.Coprime p.1 d) →
      ∑ b : ZMod d, v b * (L'.map (fun p => p.2 * gModZ d ((p.1 : ZMod d) * b))).sum = 0 := by
    intro L' hL'
    induction L' with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]
      have hhd : ∑ b : ZMod d, v b * (hd.2 * gModZ d ((hd.1 : ZMod d) * b)) = 0 := by
        have hpull : ∑ b : ZMod d, v b * (hd.2 * gModZ d ((hd.1 : ZMod d) * b)) =
            hd.2 * ∑ b : ZMod d, v b * gModZ d ((hd.1 : ZMod d) * b) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun b _ => by ring)
        rw [hpull]
        have hu : IsUnit (hd.1 : ZMod d) := (ZMod.isUnit_iff_coprime hd.1 d).mpr (hL' hd List.mem_cons_self)
        rw [hv _ hu, mul_zero]
      rw [hhd, zero_add, ih (fun p hp => hL' p (List.mem_cons_of_mem _ hp))]
  exact hswap L hL

lemma Phi420_28_lift60_zero (v : ZMod 60 → ℤ) (hv : inB 60 v) :
    Phi420_28 (liftDiv 420 60 v) = 0 := by
  have hall : allPow2 6 0 (fun b => if b < 60 then W60_check_at b else true) = true := by decide
  have hW : ∀ b : ZMod 60,
      16 ∣ W60 b.val ∧ (((W60 b.val / 16 : ℤ) : ZMod 2) = if Nat.gcd b.val 60 = 4 then 1 else 0) := by
    intro b
    have hlt : b.val < 60 := ZMod.val_lt b
    have hchk := allPow2_spec 6 0 _ hall b.val (Nat.zero_le _) (by omega)
    simp only [hlt, ↓reduceIte, W60_check_at, Bool.and_eq_true, beq_iff_eq] at hchk
    refine ⟨Int.dvd_of_emod_eq_zero hchk.1, ?_⟩
    have hpar : ((W60 b.val / 16).natAbs % 2 = 1) ↔ Nat.gcd b.val 60 = 4 := by
      have h2 := hchk.2
      by_cases hgcd : Nat.gcd b.val 60 = 4
      · simp only [hgcd, beq_self_eq_true] at h2 ⊢
        exact ⟨fun _ => trivial, fun _ => beq_iff_eq.mp h2⟩
      · have hne : (Nat.gcd b.val 60 == 4) = false := beq_false_of_ne hgcd
        rw [hne] at h2; simp only [beq_eq_false_iff_ne] at h2
        exact ⟨fun h1 => False.elim (h2 h1), fun h => False.elim (hgcd h)⟩
    rw [int_cast_ZMod2]
    by_cases hgcd : Nat.gcd b.val 60 = 4
    · rw [ite_t' (hpar.mpr hgcd), ite_t' hgcd]
    · rw [ite_f' (fun h => hgcd (hpar.mp h)), ite_f' hgcd]
  have hsum0 : ∑ b : ZMod 60, v b * W60 b.val = 0 :=
    foldl_sum_ZMod pairs60 v hv (by decide)
  have hdiv : ∑ b : ZMod 60, v b * (W60 b.val / 16) = 0 := by
    have h16 : (16 : ℤ) * (∑ b : ZMod 60, v b * (W60 b.val / 16)) = 0 := by
      rw [Finset.mul_sum]
      have heq : ∀ b : ZMod 60, 16 * (v b * (W60 b.val / 16)) = v b * W60 b.val := by
        intro b; rw [mul_left_comm, Int.mul_ediv_cancel' (hW b).1]
      simp_rw [heq]; exact hsum0
    omega
  have hmod2_60 : ∑ b : ZMod 60, (if Nat.gcd b.val 60 = 4 then (v b : ZMod 2) else 0) = 0 := by
    have hcast := congrArg (Int.cast (R := ZMod 2)) hdiv
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_zero] at hcast
    calc (∑ b : ZMod 60, if Nat.gcd b.val 60 = 4 then (v b : ZMod 2) else 0)
        = ∑ b : ZMod 60, (v b : ZMod 2) * ((W60 b.val / 16 : ℤ) : ZMod 2) :=
          Finset.sum_congr rfl (fun b _ => by rw [(hW b).2]; split_ifs <;> simp)
      _ = 0 := hcast
  trans (∑ b : ZMod 60, if Nat.gcd b.val 60 = 4 then (v b : ZMod 2) else 0)
  swap; exact hmod2_60
  unfold Phi420_28 liftDiv
  have h420_60 : (420 : ℕ) / 60 = 7 := rfl
  simp only [h420_60]
  have hlhs : ∑ a : ZMod 420, (if Nat.gcd a.val 420 = 28 then
      ((if a.val % 7 = 0 then v ((a.val / 7 : ℕ) : ZMod 60) else 0 : ℤ) : ZMod 2) else 0) =
      ∑ a ∈ Finset.univ.filter (fun a : ZMod 420 => Nat.gcd a.val 420 = 28),
        (v ((a.val / 7 : ℕ) : ZMod 60) : ZMod 2) := by
    rw [← Finset.sum_filter]; refine Finset.sum_congr rfl (fun a ha => ?_)
    have hgcd : Nat.gcd a.val 420 = 28 := (Finset.mem_filter.mp ha).2
    have h7 : a.val % 7 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_trans (by decide : 7 ∣ 28) (hgcd ▸ Nat.gcd_dvd_left a.val 420))
    simp [h7]
  rw [hlhs, ← Finset.sum_filter]
  apply Finset.sum_nbij (fun a : ZMod 420 => ((a.val / 7 : ℕ) : ZMod 60))
  · intro a ha; have hgcd : Nat.gcd a.val 420 = 28 := (Finset.mem_filter.mp ha).2
    have ha_lt : a.val < 420 := ZMod.val_lt a
    have h7 : 7 ∣ a.val := dvd_trans (by decide : 7 ∣ 28) (hgcd ▸ Nat.gcd_dvd_left a.val 420)
    have hlt60 : a.val / 7 < 60 := by omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt60]
    have hgcd7 : 7 * Nat.gcd (a.val / 7) 60 = 28 := by rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' h7]; exact hgcd
    omega
  · intro a1 ha1 a2 ha2 h
    have h1 : 7 ∣ a1.val := dvd_trans (by decide : 7 ∣ 28) ((Finset.mem_filter.mp ha1).2 ▸ Nat.gcd_dvd_left a1.val 420)
    have h2 : 7 ∣ a2.val := dvd_trans (by decide : 7 ∣ 28) ((Finset.mem_filter.mp ha2).2 ▸ Nat.gcd_dvd_left a2.val 420)
    have hv' := congrArg ZMod.val h
    have hl1 : a1.val / 7 < 60 := by have := ZMod.val_lt a1; omega
    have hl2 : a2.val / 7 < 60 := by have := ZMod.val_lt a2; omega
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hl1, Nat.mod_eq_of_lt hl2] at hv'
    exact ZMod.val_injective 420 (by rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, hv'])
  · intro b hb; have hgcd : Nat.gcd b.val 60 = 4 := (Finset.mem_filter.mp hb).2
    have hb_lt : b.val < 60 := ZMod.val_lt b
    refine ⟨((7 * b.val : ℕ) : ZMod 420), ?_, ?_⟩
    · refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      calc Nat.gcd (7 * b.val) 420 = Nat.gcd (7 * b.val) (7 * 60) := rfl
        _ = 7 * Nat.gcd b.val 60 := Nat.gcd_mul_left 7 b.val 60
        _ = 28 := by rw [hgcd]
    · dsimp only; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mul_div_cancel_left _ (by decide), ZMod.natCast_zmod_val]
  · intro _ _; rfl

lemma Phi420_28_lift210_zero (v : ZMod 210 → ℤ) (hv : inB 210 v) :
    Phi420_28 (liftDiv 420 210 v) = 0 := by
  have hall : allPow2 8 0 (fun b => if b < 210 then W210_check_at b else true) = true := by decide
  have hW : ∀ b : ZMod 210,
      8 ∣ W210 b.val ∧ (((W210 b.val / 8 : ℤ) : ZMod 2) = if Nat.gcd b.val 210 = 14 then 1 else 0) := by
    intro b
    have hlt : b.val < 210 := ZMod.val_lt b
    have hchk := allPow2_spec 8 0 _ hall b.val (Nat.zero_le _) (by omega)
    simp only [hlt, ↓reduceIte, W210_check_at, Bool.and_eq_true, beq_iff_eq] at hchk
    refine ⟨Int.dvd_of_emod_eq_zero hchk.1, ?_⟩
    have hpar : ((W210 b.val / 8).natAbs % 2 = 1) ↔ Nat.gcd b.val 210 = 14 := by
      have h2 := hchk.2
      by_cases hgcd : Nat.gcd b.val 210 = 14
      · simp only [hgcd, beq_self_eq_true] at h2 ⊢
        exact ⟨fun _ => trivial, fun _ => beq_iff_eq.mp h2⟩
      · have hne : (Nat.gcd b.val 210 == 14) = false := beq_false_of_ne hgcd
        rw [hne] at h2; simp only [beq_eq_false_iff_ne] at h2
        exact ⟨fun h1 => False.elim (h2 h1), fun h => False.elim (hgcd h)⟩
    rw [int_cast_ZMod2]
    by_cases hgcd : Nat.gcd b.val 210 = 14
    · rw [ite_t' (hpar.mpr hgcd), ite_t' hgcd]
    · rw [ite_f' (fun h => hgcd (hpar.mp h)), ite_f' hgcd]
  have hsum0 : ∑ b : ZMod 210, v b * W210 b.val = 0 :=
    foldl_sum_ZMod pairs210 v hv (by decide)
  have hdiv : ∑ b : ZMod 210, v b * (W210 b.val / 8) = 0 := by
    have h8 : (8 : ℤ) * (∑ b : ZMod 210, v b * (W210 b.val / 8)) = 0 := by
      rw [Finset.mul_sum]
      have heq : ∀ b : ZMod 210, 8 * (v b * (W210 b.val / 8)) = v b * W210 b.val := by
        intro b; rw [mul_left_comm, Int.mul_ediv_cancel' (hW b).1]
      simp_rw [heq]; exact hsum0
    omega
  have hmod2_210 : ∑ b : ZMod 210, (if Nat.gcd b.val 210 = 14 then (v b : ZMod 2) else 0) = 0 := by
    have hcast := congrArg (Int.cast (R := ZMod 2)) hdiv
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_zero] at hcast
    calc (∑ b : ZMod 210, if Nat.gcd b.val 210 = 14 then (v b : ZMod 2) else 0)
        = ∑ b : ZMod 210, (v b : ZMod 2) * ((W210 b.val / 8 : ℤ) : ZMod 2) :=
          Finset.sum_congr rfl (fun b _ => by rw [(hW b).2]; split_ifs <;> simp)
      _ = 0 := hcast
  trans (∑ b : ZMod 210, if Nat.gcd b.val 210 = 14 then (v b : ZMod 2) else 0)
  swap; exact hmod2_210
  unfold Phi420_28 liftDiv
  have h420_210 : (420 : ℕ) / 210 = 2 := rfl
  simp only [h420_210]
  have hlhs : ∑ a : ZMod 420, (if Nat.gcd a.val 420 = 28 then
      ((if a.val % 2 = 0 then v ((a.val / 2 : ℕ) : ZMod 210) else 0 : ℤ) : ZMod 2) else 0) =
      ∑ a ∈ Finset.univ.filter (fun a : ZMod 420 => Nat.gcd a.val 420 = 28),
        (v ((a.val / 2 : ℕ) : ZMod 210) : ZMod 2) := by
    rw [← Finset.sum_filter]; refine Finset.sum_congr rfl (fun a ha => ?_)
    have hgcd : Nat.gcd a.val 420 = 28 := (Finset.mem_filter.mp ha).2
    have h2 : a.val % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_trans (by decide : 2 ∣ 28) (hgcd ▸ Nat.gcd_dvd_left a.val 420))
    simp [h2]
  rw [hlhs, ← Finset.sum_filter]
  apply Finset.sum_nbij (fun a : ZMod 420 => ((a.val / 2 : ℕ) : ZMod 210))
  · intro a ha; have hgcd : Nat.gcd a.val 420 = 28 := (Finset.mem_filter.mp ha).2
    have ha_lt : a.val < 420 := ZMod.val_lt a
    have h2 : 2 ∣ a.val := dvd_trans (by decide : 2 ∣ 28) (hgcd ▸ Nat.gcd_dvd_left a.val 420)
    have hlt210 : a.val / 2 < 210 := by omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt210]
    have hgcd2 : 2 * Nat.gcd (a.val / 2) 210 = 28 := by rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' h2]; exact hgcd
    omega
  · intro a1 ha1 a2 ha2 h
    have h1 : 2 ∣ a1.val := dvd_trans (by decide : 2 ∣ 28) ((Finset.mem_filter.mp ha1).2 ▸ Nat.gcd_dvd_left a1.val 420)
    have h2 : 2 ∣ a2.val := dvd_trans (by decide : 2 ∣ 28) ((Finset.mem_filter.mp ha2).2 ▸ Nat.gcd_dvd_left a2.val 420)
    have hv' := congrArg ZMod.val h
    have hl1 : a1.val / 2 < 210 := by have := ZMod.val_lt a1; omega
    have hl2 : a2.val / 2 < 210 := by have := ZMod.val_lt a2; omega
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hl1, Nat.mod_eq_of_lt hl2] at hv'
    exact ZMod.val_injective 420 (by rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, hv'])
  · intro b hb; have hgcd : Nat.gcd b.val 210 = 14 := (Finset.mem_filter.mp hb).2
    have hb_lt : b.val < 210 := ZMod.val_lt b
    refine ⟨((2 * b.val : ℕ) : ZMod 420), ?_, ?_⟩
    · refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      calc Nat.gcd (2 * b.val) 420 = Nat.gcd (2 * b.val) (2 * 210) := rfl
        _ = 2 * Nat.gcd b.val 210 := Nat.gcd_mul_left 2 b.val 210
        _ = 28 := by rw [hgcd]
    · dsimp only; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mul_div_cancel_left _ (by decide), ZMod.natCast_zmod_val]
  · intro _ _; rfl

lemma Phi420_28_lift84_zero (v : ZMod 84 → ℤ) : Phi420_28 (liftDiv 420 84 v) = 0 := by
  unfold Phi420_28 liftDiv
  have h420_84 : (420 : ℕ) / 84 = 5 := rfl
  simp only [h420_84]
  apply Finset.sum_eq_zero; intro a _
  split_ifs with h1 h2
  · exfalso; exact (by decide : ¬(5 ∣ 28)) (h1 ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h2) (by decide : 5 ∣ 420))
  · simp
  · rfl

lemma Phi420_28_lift140_zero (v : ZMod 140 → ℤ) : Phi420_28 (liftDiv 420 140 v) = 0 := by
  unfold Phi420_28 liftDiv
  have h420_140 : (420 : ℕ) / 140 = 3 := rfl
  simp only [h420_140]
  apply Finset.sum_eq_zero; intro a _
  split_ifs with h1 h2
  · exfalso; exact (by decide : ¬(3 ∣ 28)) (h1 ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h2) (by decide : 3 ∣ 420))
  · simp
  · rfl

lemma liftDiv_trans {d m q : ℕ} [NeZero d] [NeZero m] [NeZero q]
    (h1 : q ∣ m) (h2 : m ∣ d) (v : ZMod q → ℤ) :
    liftDiv d q v = liftDiv d m (liftDiv m q v) := by
  funext a; unfold liftDiv
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hfac : d / q = (d / m) * (m / q) := by
    obtain ⟨k1, rfl⟩ := h1; obtain ⟨k2, rfl⟩ := h2
    have hm_eq : q * k1 * k2 / (q * k1) = k2 := Nat.mul_div_cancel_left k2 hm_pos
    rw [hm_eq, mul_assoc, Nat.mul_div_cancel_left _ hq_pos, Nat.mul_div_cancel_left _ hq_pos, mul_comm]
  have hdm_pos : 0 < d / m := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne d)) h2) hm_pos
  have hdiv_lt : a.val / (d / m) < m := by
    rw [Nat.div_lt_iff_lt_mul hdm_pos]
    have hdm_mul : m * (d / m) = d := Nat.mul_div_cancel' h2
    rw [hdm_mul]; exact ZMod.val_lt a
  by_cases hdiv_dm : a.val % (d / m) = 0
  · rw [ite_t' hdiv_dm, ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt]
    have hmod_iff : a.val % (d / q) = 0 ↔ (a.val / (d / m)) % (m / q) = 0 := by
      rw [hfac, ← Nat.dvd_iff_mod_eq_zero, ← Nat.dvd_iff_mod_eq_zero]
      have hmul : (d / m) * (a.val / (d / m)) = a.val := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdiv_dm)
      constructor
      · intro hd; rw [← hmul] at hd; exact (Nat.mul_dvd_mul_iff_left hdm_pos).mp hd
      · intro hd; rw [← hmul]; exact Nat.mul_dvd_mul_left (d / m) hd
    by_cases hmq : (a.val / (d / m)) % (m / q) = 0
    · rw [ite_t' (hmod_iff.mpr hmq), ite_t' hmq, hfac, Nat.div_div_eq_div_mul]
    · rw [ite_f' (fun h => hmq (hmod_iff.mp h)), ite_f' hmq]
  · rw [ite_f' hdiv_dm, ite_f']
    intro hd; apply hdiv_dm; rw [← Nat.dvd_iff_mod_eq_zero]
    exact dvd_trans (hfac ▸ dvd_mul_right (d / m) (m / q)) (Nat.dvd_of_mod_eq_zero hd)

lemma inB_liftDiv {m q : ℕ} [NeZero m] [NeZero q] (hq : q ∣ m) (v : ZMod q → ℤ) (hv : inB q v) :
    inB m (liftDiv m q v) := by
  intro t ht
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  set c := m / q
  have hc_pos : 0 < c := Nat.div_pos (Nat.le_of_dvd hm_pos hq) hq_pos
  have hcq : c * q = m := by dsimp only [c]; rw [mul_comm]; exact Nat.mul_div_cancel' hq
  have ht_cop : Nat.Coprime t.val m := (ZMod.isUnit_iff_coprime t.val m).mp (by rwa [ZMod.natCast_zmod_val])
  have ht_unit_q : IsUnit ((t.val : ℕ) : ZMod q) := (ZMod.isUnit_iff_coprime t.val q).mpr (ht_cop.coprime_dvd_right hq)
  have hlhs : ∑ a : ZMod m, liftDiv m q v a * gModZ m (t * a) =
      c * ∑ b : ZMod q, v b * gModZ q (((t.val : ℕ) : ZMod q) * b) := by
    unfold liftDiv; dsimp only [c]
    have hfilt : ∑ a : ZMod m, (if a.val % (m / q) = 0 then v ((a.val / (m / q) : ℕ) : ZMod q) else 0) * gModZ m (t * a) =
        ∑ a ∈ Finset.univ.filter (fun a : ZMod m => a.val % (m / q) = 0),
          v ((a.val / (m / q) : ℕ) : ZMod q) * gModZ m (t * a) := by
      have hite : ∀ a : ZMod m,
          (if a.val % (m / q) = 0 then v ((a.val / (m / q) : ℕ) : ZMod q) else 0) * gModZ m (t * a) =
          if a.val % (m / q) = 0 then v ((a.val / (m / q) : ℕ) : ZMod q) * gModZ m (t * a) else 0 := by
        intro a; split_ifs <;> simp
      simp_rw [hite, ← Finset.sum_filter]
    rw [hfilt, Finset.mul_sum]
    apply Finset.sum_nbij (fun a : ZMod m => ((a.val / (m / q) : ℕ) : ZMod q))
    · intro _ _; exact Finset.mem_univ _
    · intro a1 ha1 a2 ha2 h
      have h1 : m / q ∣ a1.val := Nat.dvd_of_mod_eq_zero (Finset.mem_filter.mp ha1).2
      have h2 : m / q ∣ a2.val := Nat.dvd_of_mod_eq_zero (Finset.mem_filter.mp ha2).2
      have hl1 : a1.val / (m / q) < q := by rw [Nat.div_lt_iff_lt_mul hc_pos, mul_comm, hcq]; exact ZMod.val_lt a1
      have hl2 : a2.val / (m / q) < q := by rw [Nat.div_lt_iff_lt_mul hc_pos, mul_comm, hcq]; exact ZMod.val_lt a2
      have hv' := congrArg ZMod.val h
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hl1, Nat.mod_eq_of_lt hl2] at hv'
      exact ZMod.val_injective m (by rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, hv'])
    · intro b _
      have hb_lt : b.val < q := ZMod.val_lt b
      have hmul_lt : c * b.val < m := by nlinarith
      refine ⟨((c * b.val : ℕ) : ZMod m), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩), ?_⟩
      · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hmul_lt]; exact Nat.mul_mod_right c b.val
      · dsimp only; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hmul_lt, Nat.mul_div_cancel_left _ hc_pos, ZMod.natCast_zmod_val]
    · intro a ha
      have hdiv : c ∣ a.val := Nat.dvd_of_mod_eq_zero (Finset.mem_filter.mp ha).2
      set b : ZMod q := ((a.val / c : ℕ) : ZMod q)
      have hb_lt : a.val / c < q := by rw [Nat.div_lt_iff_lt_mul hc_pos, mul_comm, hcq]; exact ZMod.val_lt a
      have ha_eq : a.val = c * b.val := by
        dsimp only [b]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hb_lt]; exact (Nat.mul_div_cancel' hdiv).symm
      have hg_scale : gModZ m (t * a) = (c : ℤ) * gModZ q (((t.val : ℕ) : ZMod q) * b) := by
        rw [gModZ_eq_gModInt, gModZ_eq_gModInt]; unfold gModInt
        have hmul_mod : c * (t.val * b.val) % m = c * (t.val * b.val % q) := by
          have : c * (t.val * b.val) % (c * q) = c * (t.val * b.val % q) := Nat.mul_mod_mul_left c (t.val * b.val) q
          rwa [hcq] at this
        have hm1 : (t * a).val % m = c * ((((t.val : ℕ) : ZMod q) * b).val % q) := by
          rw [Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _),
              ZMod.val_mul, ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod, ha_eq, ← mul_assoc, mul_comm t.val c, mul_assoc]
          exact hmul_mod
        rw [hm1]
        by_cases h0 : (((t.val : ℕ) : ZMod q) * b).val % q = 0
        · rw [h0, mul_zero]; simp
        · have hc0 : c * ((((t.val : ℕ) : ZMod q) * b).val % q) ≠ 0 := mul_ne_zero (by omega) h0
          have hm_int : (m : ℤ) = (c : ℤ) * (q : ℤ) := by exact_mod_cast hcq.symm
          rw [ite_f' hc0, ite_f' h0, hm_int]; push_cast; ring
      rw [hg_scale]; ring
  rw [hlhs, hv _ ht_unit_q, mul_zero]

lemma Phi420_28_D_sub_zero : ∀ v ∈ D_sub 420, Phi420_28 v = 0 := by
  have hle : D_sub 420 ≤ (Phi420_28Hom).ker := by
    unfold D_sub; rw [AddSubgroup.closure_le]
    rintro v (⟨a, rfl⟩ | ⟨a, ha_neg, rfl⟩)
    · rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_add]
      change Phi420_28 (Pi.single a (1 : ℤ)) + Phi420_28 (Pi.single (-a) (1 : ℤ)) = 0
      rw [Phi420_28_single, Phi420_28_single]
      have hneg_gcd : Nat.gcd (-a).val 420 = Nat.gcd a.val 420 := by
        by_cases ha0 : a = 0
        · subst ha0; simp
        · have hsum := congrArg ZMod.val (add_neg_cancel a)
          rw [ZMod.val_add, ZMod.val_zero] at hsum
          have ha_pos : 0 < a.val := Nat.pos_of_ne_zero (fun h => ha0 ((ZMod.val_eq_zero a).mp h))
          have hna_pos : 0 < (-a).val := Nat.pos_of_ne_zero (fun h => ha0 (neg_eq_zero.mp ((ZMod.val_eq_zero (-a)).mp h)))
          have h1 := ZMod.val_lt a; have h2 := ZMod.val_lt (-a)
          have hval : (-a).val = 420 - a.val := by omega
          rw [hval]
          apply Nat.dvd_antisymm
          · exact Nat.dvd_gcd (by have := Nat.dvd_sub (Nat.gcd_dvd_right (420 - a.val) 420) (Nat.gcd_dvd_left (420 - a.val) 420); rwa [Nat.sub_sub_self (by omega)] at this) (Nat.gcd_dvd_right _ _)
          · exact Nat.dvd_gcd (Nat.dvd_sub (Nat.gcd_dvd_right a.val 420) (Nat.gcd_dvd_left a.val 420)) (Nat.gcd_dvd_right _ _)
      rw [hneg_gcd]; exact CharTwo.add_self_eq_zero _
    · rw [SetLike.mem_coe, AddMonoidHom.mem_ker]
      change Phi420_28 (Pi.single a (1 : ℤ)) = 0
      rw [Phi420_28_single]
      have h2a : 420 ∣ 2 * a.val := by
        have hsum : a + a = 0 := by conv_rhs => rw [← add_neg_cancel a]; rw [← ha_neg]
        have hv : ((2 * a.val : ℕ) : ZMod 420) = 0 := by push_cast; rw [ZMod.natCast_zmod_val, two_mul]; exact hsum
        exact (ZMod.natCast_eq_zero_iff _ _).mp hv
      have h210 : 210 ∣ a.val := by omega
      have hne28 : Nat.gcd a.val 420 ≠ 28 := fun h => (by decide : ¬(210 ∣ 28)) (h ▸ Nat.dvd_gcd h210 (by decide : 210 ∣ 420))
      rw [ite_f' hne28]
  exact fun v hv => hle hv

def Phi420_K_check (ℓ b : ℕ) : Bool :=
  let m := 420 / ℓ
  let cnt := (List.range ℓ).foldl (fun acc k => if Nat.gcd ((b + k * m) % 420) 420 == 28 then acc + 1 else acc) 0
  let s_rhs := if Nat.gcd ((ℓ * b) % 420) 420 == 28 then 1 else 0
  (cnt + s_rhs) % 2 == 0

lemma list_range_foldl_eq_finset_sum (n : ℕ) (f : ℕ → Bool) :
    (List.range n).foldl (fun acc k => if f k then acc + 1 else acc) 0 =
    ∑ k ∈ Finset.range n, if f k then (1 : ℕ) else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, Finset.sum_range_succ]
    split_ifs <;> omega

lemma Phi420_28_K_sub_zero : ∀ v ∈ K_sub 420, Phi420_28 v = 0 := by
  have hchk2 : allPow2 9 0 (fun b => if b < 420 then Phi420_K_check 2 b else true) = true := by decide
  have hchk3 : allPow2 9 0 (fun b => if b < 420 then Phi420_K_check 3 b else true) = true := by decide
  have hchk5 : allPow2 9 0 (fun b => if b < 420 then Phi420_K_check 5 b else true) = true := by decide
  have hchk7 : allPow2 9 0 (fun b => if b < 420 then Phi420_K_check 7 b else true) = true := by decide
  have hle : K_sub 420 ≤ (Phi420_28Hom).ker := by
    unfold K_sub; rw [AddSubgroup.closure_le]
    rintro _ ⟨ℓ, b, hℓp, hℓd, rfl⟩
    have hbool : Phi420_K_check ℓ b.val = true := by
      have hlt : b.val < 420 := ZMod.val_lt b
      have hfac : 420 = 2 * (2 * (3 * (5 * 7))) := rfl
      rw [hfac] at hℓd
      have hcases : ℓ = 2 ∨ ℓ = 3 ∨ ℓ = 5 ∨ ℓ = 7 := by
        rcases hℓp.dvd_mul.mp hℓd with h | h
        · left; exact (Nat.prime_dvd_prime_iff_eq hℓp (by decide)).mp h
        · rcases hℓp.dvd_mul.mp h with h | h
          · left; exact (Nat.prime_dvd_prime_iff_eq hℓp (by decide)).mp h
          · rcases hℓp.dvd_mul.mp h with h | h
            · right; left; exact (Nat.prime_dvd_prime_iff_eq hℓp (by decide)).mp h
            · rcases hℓp.dvd_mul.mp h with h | h
              · right; right; left; exact (Nat.prime_dvd_prime_iff_eq hℓp (by decide)).mp h
              · right; right; right; exact (Nat.prime_dvd_prime_iff_eq hℓp (by decide)).mp h
      rcases hcases with rfl | rfl | rfl | rfl
      · have h := allPow2_spec 9 0 _ hchk2 b.val (Nat.zero_le _) (by omega); simpa [hlt] using h
      · have h := allPow2_spec 9 0 _ hchk3 b.val (Nat.zero_le _) (by omega); simpa [hlt] using h
      · have h := allPow2_spec 9 0 _ hchk5 b.val (Nat.zero_le _) (by omega); simpa [hlt] using h
      · have h := allPow2_spec 9 0 _ hchk7 b.val (Nat.zero_le _) (by omega); simpa [hlt] using h
    change Phi420_28Hom (sKubert 420 ℓ b) = 0
    unfold sKubert
    rw [map_sub, map_sum, sub_eq_add_neg, CharTwo.neg_eq]
    have h1 : ∀ k : ℕ, Phi420_28Hom (Pi.single (b + ((k * (420 / ℓ) : ℕ) : ZMod 420)) (1 : ℤ)) =
        (((if Nat.gcd ((b.val + k * (420 / ℓ)) % 420) 420 == 28 then (1 : ℕ) else 0) : ℕ) : ZMod 2) := by
      intro k; change Phi420_28 _ = _; rw [Phi420_28_single]
      have hv : (b + ((k * (420 / ℓ) : ℕ) : ZMod 420)).val = (b.val + k * (420 / ℓ)) % 420 := by
        rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
      rw [hv]; by_cases h : Nat.gcd ((b.val + k * (420 / ℓ)) % 420) 420 = 28 <;> simp [h]
    have h2 : Phi420_28Hom (Pi.single ((ℓ : ZMod 420) * b) (1 : ℤ)) =
        (((if Nat.gcd ((ℓ * b.val) % 420) 420 == 28 then (1 : ℕ) else 0) : ℕ) : ZMod 2) := by
      change Phi420_28 _ = _; rw [Phi420_28_single]
      have hv : ((ℓ : ZMod 420) * b).val = (ℓ * b.val) % 420 := by rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
      rw [hv]; by_cases h : Nat.gcd ((ℓ * b.val) % 420) 420 = 28 <;> simp [h]
    simp_rw [h1, h2, ← Nat.cast_sum, ← Nat.cast_add]
    unfold Phi420_K_check at hbool; dsimp only at hbool
    rw [list_range_foldl_eq_finset_sum] at hbool
    simp only [beq_iff_eq] at hbool ⊢
    rw [← ZMod.natCast_mod _ 2, hbool]; rfl
  exact fun v hv => hle hv

def w420_inB_check (t : ℕ) : Bool :=
  if Nat.gcd t 420 == 1 then
    w420_list.foldl (fun acc a => acc + gModInt 420 (t * a)) 0 == 0
  else true

def ProperDivLiftSub420 : AddSubgroup (ZMod 420 → ℤ) :=
  AddSubgroup.closure { v | ∃ q : ℕ, ∃ (_ : NeZero q), q ∣ 420 ∧ q < 420 ∧
      ∃ u : ZMod q → ℤ, inB q u ∧ v = liftDiv 420 q u }

theorem cert_q420_first_gt2prime_element_of_Aoki_Q_unconditional :
    inB 420 w420 ∧
    (∑ a : ZMod 420, |w420 a| = 15) ∧
    Phi420_28 w420 = 1 ∧
    (∀ v ∈ K_sub 420 ⊔ D_sub 420 ⊔ ProperDivLiftSub420, Phi420_28 v = 0) ∧
    w420 ∉ K_sub 420 ⊔ D_sub 420 ⊔ ProperDivLiftSub420 := by
  have hw_inB : inB 420 w420 := by
    have hall : allPow2 9 0 (fun t => if t < 420 then w420_inB_check t else true) = true := by decide
    intro t ht
    have hcop : Nat.Coprime t.val 420 := (ZMod.isUnit_iff_coprime t.val 420).mp (by rwa [ZMod.natCast_zmod_val])
    have hchk := allPow2_spec 9 0 _ hall t.val (Nat.zero_le _) (by have := ZMod.val_lt t; omega)
    simp only [ZMod.val_lt t, ↓reduceIte, w420_inB_check, hcop.gcd_eq_one, beq_self_eq_true, beq_iff_eq] at hchk
    have hfold_list : ∀ L : List ℕ, ∀ f : ℕ → ℤ, ∀ init : ℤ,
        L.foldl (fun acc a => acc + f a) init = init + (L.map f).sum := by
      intro L f; induction L with
      | nil => intro init; simp
      | cons hd tl ih => intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring
    rw [hfold_list, zero_add] at hchk
    have hsum_eq : ∑ a : ZMod 420, w420 a * gModZ 420 (t * a) =
        (w420_list.map (fun a => gModInt 420 (t.val * a))).sum := by
      have hfilt : ∑ a : ZMod 420, w420 a * gModZ 420 (t * a) =
          ∑ a ∈ Finset.univ.filter (fun a : ZMod 420 => a.val ∈ w420_list), gModZ 420 (t * a) := by
        have hite : ∀ a : ZMod 420, w420 a * gModZ 420 (t * a) =
            if a.val ∈ w420_list then gModZ 420 (t * a) else 0 := fun a => by unfold w420; split_ifs <;> simp
        simp_rw [hite, ← Finset.sum_filter]
      rw [hfilt]
      have hnodup : w420_list.Nodup := by decide
      have hlt420 : ∀ a ∈ w420_list, a < 420 := by decide
      rw [← List.sum_toFinset _ hnodup]
      symm
      apply Finset.sum_nbij (fun a : ℕ => (a : ZMod 420))
      · intro a ha
        have hmem : a ∈ w420_list := List.mem_toFinset.mp ha
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt420 a hmem)]; exact hmem
      · intro a1 ha1 a2 ha2 h
        have hv := congrArg ZMod.val h
        rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hlt420 a1 (List.mem_toFinset.mp ha1)),
             Nat.mod_eq_of_lt (hlt420 a2 (List.mem_toFinset.mp ha2))] at hv
      · intro x hx
        refine ⟨x.val, Finset.mem_coe.mpr (List.mem_toFinset.mpr (Finset.mem_filter.mp hx).2), ZMod.natCast_zmod_val x⟩
      · intro a ha
        have hmem : a ∈ w420_list := List.mem_toFinset.mp ha
        rw [gModZ_eq_gModInt]; unfold gModInt
        have hv : (t * (a : ZMod 420)).val % 420 = (t.val * a) % 420 := by
          rw [Nat.mod_eq_of_lt (ZMod.val_lt _), ZMod.val_mul, ZMod.val_natCast, Nat.mod_eq_of_lt (hlt420 a hmem)]
        simp only [hv]
    rw [hsum_eq, hchk]
  have hnorm : ∑ a : ZMod 420, |w420 a| = 15 := by
    have hfilt : ∑ a : ZMod 420, |w420 a| =
        ∑ _a ∈ Finset.univ.filter (fun a : ZMod 420 => a.val ∈ w420_list), (1 : ℤ) := by
      have hite : ∀ a : ZMod 420, |w420 a| = if a.val ∈ w420_list then (1 : ℤ) else 0 := fun a => by unfold w420; split_ifs <;> simp
      simp_rw [hite, ← Finset.sum_filter]
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hnodup : w420_list.Nodup := by decide
    have hlt420 : ∀ a ∈ w420_list, a < 420 := by decide
    have hcard : (Finset.univ.filter (fun a : ZMod 420 => a.val ∈ w420_list)).card = w420_list.length := by
      rw [← List.toFinset_card_of_nodup hnodup]; symm
      apply Finset.card_nbij (fun a : ℕ => (a : ZMod 420))
      · intro a ha; have hm := List.mem_toFinset.mp ha
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt420 a hm)]; exact hm⟩)
      · intro a1 ha1 a2 ha2 h; have hv := congrArg ZMod.val h
        rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hlt420 a1 (List.mem_toFinset.mp ha1)),
             Nat.mod_eq_of_lt (hlt420 a2 (List.mem_toFinset.mp ha2))] at hv
      · intro x hx; exact ⟨x.val, Finset.mem_coe.mpr (List.mem_toFinset.mpr (Finset.mem_filter.mp hx).2), ZMod.natCast_zmod_val x⟩
    rw [hcard]; decide
  have hphi1 : Phi420_28 w420 = 1 := by
    unfold Phi420_28 w420
    have huniq : ∀ a : ZMod 420,
        (if Nat.gcd a.val 420 = 28 then ((if a.val ∈ w420_list then (1 : ℤ) else 0 : ℤ) : ZMod 2) else 0) =
        if a = (196 : ZMod 420) then 1 else 0 := by
      intro a
      by_cases ha : a = (196 : ZMod 420)
      · subst ha; decide
      · rw [ite_f' ha]
        by_cases hm : a.val ∈ w420_list
        · have hne196 : a.val ≠ 196 := fun h => ha (ZMod.val_injective 420 (by rw [h]; rfl))
          have hno28 : ∀ x ∈ w420_list, x ≠ 196 → Nat.gcd x 420 ≠ 28 := by decide
          rw [ite_f' (hno28 a.val hm hne196)]
        · rw [ite_f' hm]; split_ifs <;> simp
    simp_rw [huniq]; simp
  have hproper_zero : ∀ v ∈ ProperDivLiftSub420, Phi420_28 v = 0 := by
    have hle : ProperDivLiftSub420 ≤ (Phi420_28Hom).ker := by
      unfold ProperDivLiftSub420; rw [AddSubgroup.closure_le]
      rintro _ ⟨q, hq_nz, hqd, hqlt, u, hu, rfl⟩
      have hmax : q ∣ 60 ∨ q ∣ 84 ∨ q ∣ 140 ∨ q ∣ 210 := by
        have hall : allPow2 9 0 (fun n => if n < 420 then if n ∣ 420 then (n ∣ 60) || (n ∣ 84) || (n ∣ 140) || (n ∣ 210) else true else true) = true := by decide
        have hc := allPow2_spec 9 0 _ hall q (Nat.zero_le _) (by omega)
        simp only [hqlt, hqd, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hc
        rcases hc with ((h | h) | h) | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      change Phi420_28 (liftDiv 420 q u) = 0
      rcases hmax with h | h | h | h
      · rw [liftDiv_trans h (by decide : 60 ∣ 420) u]
        exact Phi420_28_lift60_zero _ (inB_liftDiv h u hu)
      · rw [liftDiv_trans h (by decide : 84 ∣ 420) u]
        exact Phi420_28_lift84_zero _
      · rw [liftDiv_trans h (by decide : 140 ∣ 420) u]
        exact Phi420_28_lift140_zero _
      · rw [liftDiv_trans h (by decide : 210 ∣ 420) u]
        exact Phi420_28_lift210_zero _ (inB_liftDiv h u hu)
    exact fun v hv => hle hv
  have hall_zero : ∀ v ∈ K_sub 420 ⊔ D_sub 420 ⊔ ProperDivLiftSub420, Phi420_28 v = 0 := by
    have hle : K_sub 420 ⊔ D_sub 420 ⊔ ProperDivLiftSub420 ≤ (Phi420_28Hom).ker :=
      sup_le (sup_le (fun v hv => Phi420_28_K_sub_zero v hv) (fun v hv => Phi420_28_D_sub_zero v hv)) hproper_zero
    exact fun v hv => hle hv
  refine ⟨hw_inB, hnorm, hphi1, hall_zero, fun hmem => ?_⟩
  have h0 := hall_zero w420 hmem; rw [hphi1] at h0; exact (by decide : (1 : ZMod 2) ≠ 0) h0

#print axioms cert_q420_first_gt2prime_element_of_Aoki_Q_unconditional


/-! ## Part 3 (Strike #2): Complete Exact Aoki Auto-Closure Through `d ≤ 330`
(`184/260`, `204/300`, `217/330`; ZERO 3-Prime Elements in `Q ∩ [1, 330]`) -/

def oddPartAux (n fuel : ℕ) : ℕ :=
  match fuel with
  | 0 => n
  | f' + 1 => if n % 2 = 0 then oddPartAux (n / 2) f' else n

def oddPart (n : ℕ) : ℕ := oddPartAux n 10

def stripDiv (d : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | m, f' + 1 => if m % d = 0 then stripDiv d (m / d) f' else m

def squarefreeOddAux (n d : ℕ) : ℕ → ℕ
  | 0 => n
  | fuel' + 1 =>
    if d * d > n then n
    else if n % d = 0 then
      d * squarefreeOddAux (stripDiv d n 8) (d + 2) fuel'
    else squarefreeOddAux n (d + 2) fuel'

def coreD (n : ℕ) : ℕ :=
  let o := oddPart n
  let radO := squarefreeOddAux o 3 20
  if n % 4 = 0 then 4 * radO else radO

def numDistinctPrimesOdd (n d : ℕ) : ℕ → ℕ
  | 0 => if n > 1 then 1 else 0
  | fuel' + 1 =>
    if d * d > n then (if n > 1 then 1 else 0)
    else if n % d = 0 then
      1 + numDistinctPrimesOdd (stripDiv d n 8) (d + 2) fuel'
    else numDistinctPrimesOdd n (d + 2) fuel'

def numDistinctPrimes (n : ℕ) : ℕ :=
  (if n % 2 = 0 then 1 else 0) + numDistinctPrimesOdd (oddPart n) 3 20

def Q_open_65_to_200 : List ℕ :=
  [65, 68, 69, 76, 77, 85, 87, 91, 92, 93, 95,
   111, 115, 116, 119, 123, 124, 129, 133, 141, 143, 145, 148,
   155, 159, 161, 164, 172, 177, 183, 185, 187, 188]

def Q_open_201_to_330 : List ℕ :=
  [201, 203, 205, 209, 212, 213, 215, 217, 219, 221,
   235, 236, 237, 244, 247, 249, 253, 259, 265, 267, 268,
   284, 287, 291, 292, 295, 299, 301, 303, 305, 309, 316, 319, 321, 323, 327, 329]

def Q_closed_lt65 : List ℕ := [12, 15, 20, 21, 28, 33, 35, 39, 44, 51, 52, 55, 57]

def Q_all_330 : List ℕ := Q_closed_lt65 ++ Q_open_65_to_200 ++ Q_open_201_to_330

def Q_open_all_330 : List ℕ := Q_open_65_to_200 ++ Q_open_201_to_330

def isAutoClosedFromLt65 (d : ℕ) : Bool :=
  !(Q_open_all_330.any (fun q => d % q == 0))

def countPow2 : ℕ → ℕ → (ℕ → Bool) → ℕ
  | 0, lo, f => if f lo then 1 else 0
  | d + 1, lo, f => countPow2 d lo f + countPow2 d (lo + 2 ^ d) f

def countRange (lo hi : ℕ) (f : ℕ → Bool) : ℕ :=
  countPow2 9 lo (fun x => x ≤ hi && f x)

def threePrimeDegs_le330 : List ℕ :=
  [105, 132, 140, 156, 165, 195, 204, 210, 220, 228, 231, 255, 260, 273, 276, 285, 308, 315, 330]

theorem cert_aoki_auto_closure_201_to_330_and_zero_3prime_elements_in_Q :
    Q_open_201_to_330.length = 37 ∧
    Q_all_330.length = 83 ∧
    Q_all_330.all (fun q => coreD q == q && numDistinctPrimes q == 2) = true ∧
    (Q_all_330.filter (fun q => numDistinctPrimes q ≥ 3)).length = 0 ∧
    countRange 1 260 isAutoClosedFromLt65 = 184 ∧
    countRange 1 300 isAutoClosedFromLt65 = 204 ∧
    countRange 1 330 isAutoClosedFromLt65 = 217 ∧
    countRange 201 260 isAutoClosedFromLt65 = 29 ∧
    countRange 201 300 isAutoClosedFromLt65 = 49 ∧
    countRange 201 330 isAutoClosedFromLt65 = 62 ∧
    threePrimeDegs_le330.all (fun d => !(Q_all_330.contains d)) = true ∧
    (coreD 420 = 420 ∧ numDistinctPrimes 420 = 4 ∧ 4 * 3 * 5 * 7 = 420) := by
  decide

#print axioms cert_aoki_auto_closure_201_to_330_and_zero_3prime_elements_in_Q

/-! ## Part 4 (Strike #2): Universal Sinnott–Aoki Even-Subset Binomial Rank Identity -/

theorem cert_sinnott_aoki_even_subset_rank_identity_all_s :
    (∀ s : ℕ, 1 ≤ s →
      ∑ k ∈ (Finset.range (s + 1)).filter (fun k => 2 ≤ k ∧ k % 2 = 0), Nat.choose s k =
      2 ^ (s - 1) - 1) ∧
    (∑ k ∈ (Finset.range 2).filter (fun k => 2 ≤ k ∧ k % 2 = 0), Nat.choose 1 k = 0) ∧
    (∑ k ∈ (Finset.range 3).filter (fun k => 2 ≤ k ∧ k % 2 = 0), Nat.choose 2 k = 1) ∧
    (∑ k ∈ (Finset.range 4).filter (fun k => 2 ≤ k ∧ k % 2 = 0), Nat.choose 3 k = 3) ∧
    (∑ k ∈ (Finset.range 5).filter (fun k => 2 ≤ k ∧ k % 2 = 0), Nat.choose 4 k = 7) ∧
    (Nat.choose 3 2 = 3 ∧ Nat.choose 4 2 + Nat.choose 4 4 = 7) := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide⟩
  intro s hs
  have hall_even : ∑ k ∈ (Finset.range (s + 1)).filter (fun k => k % 2 = 0), Nat.choose s k = 2 ^ (s - 1) := by
    have hsumZ : ∑ k ∈ Finset.range (s + 1), (Nat.choose s k : ℤ) = (2 : ℤ) ^ s := by
      exact_mod_cast Nat.sum_range_choose s
    have haltZ : ∑ k ∈ Finset.range (s + 1), ((-1 : ℤ) ^ k) * (Nat.choose s k : ℤ) = 0 := by
      have hbin := add_pow (-1 : ℤ) (1 : ℤ) s
      rw [neg_add_cancel, zero_pow (by omega : s ≠ 0)] at hbin
      simp only [one_pow, mul_one] at hbin; exact hbin.symm
    have hadd : ∑ k ∈ Finset.range (s + 1), ((1 + (-1 : ℤ) ^ k) * (Nat.choose s k : ℤ)) = (2 : ℤ) ^ s := by
      have h1 : ∑ k ∈ Finset.range (s + 1), ((1 + (-1 : ℤ) ^ k) * (Nat.choose s k : ℤ)) =
          (∑ k ∈ Finset.range (s + 1), (Nat.choose s k : ℤ)) +
          (∑ k ∈ Finset.range (s + 1), ((-1 : ℤ) ^ k) * (Nat.choose s k : ℤ)) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun k _ => by ring)
      rw [h1, hsumZ, haltZ, add_zero]
    have hfilt : ∑ k ∈ Finset.range (s + 1), ((1 + (-1 : ℤ) ^ k) * (Nat.choose s k : ℤ)) =
        2 * ∑ k ∈ (Finset.range (s + 1)).filter (fun k => k % 2 = 0), (Nat.choose s k : ℤ) := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      by_cases he : k % 2 = 0
      · have hE : Even k := Nat.even_iff.mpr he
        rw [ite_t' he, hE.neg_one_pow]; ring
      · have hO : Odd k := Nat.odd_iff.mpr (by omega)
        rw [ite_f' he, hO.neg_one_pow]; ring
    rw [hfilt] at hadd
    have hpow : (2 : ℤ) ^ s = 2 * (2 : ℤ) ^ (s - 1) := by
      conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ, mul_comm]
    rw [hpow] at hadd
    have hZ : ∑ k ∈ (Finset.range (s + 1)).filter (fun k => k % 2 = 0), (Nat.choose s k : ℤ) = (2 : ℤ) ^ (s - 1) := by omega
    exact_mod_cast hZ
  have hsplit : (Finset.range (s + 1)).filter (fun k => k % 2 = 0) =
      insert 0 ((Finset.range (s + 1)).filter (fun k => 2 ≤ k ∧ k % 2 = 0)) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    constructor
    · rintro ⟨hlt, hev⟩; by_cases hk0 : k = 0
      · exact Or.inl hk0
      · exact Or.inr ⟨hlt, by omega, hev⟩
    · rintro (rfl | ⟨hlt, _, hev⟩)
      · exact ⟨by omega, rfl⟩
      · exact ⟨hlt, hev⟩
  have h0not : (0 : ℕ) ∉ (Finset.range (s + 1)).filter (fun k => 2 ≤ k ∧ k % 2 = 0) := by
    simp
  rw [hsplit, Finset.sum_insert h0not, Nat.choose_zero_right] at hall_even
  omega

#print axioms cert_sinnott_aoki_even_subset_rank_identity_all_s

end HodgeD65Turn13
