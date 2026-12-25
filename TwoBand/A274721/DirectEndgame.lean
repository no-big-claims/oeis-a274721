import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# OEIS A274721 — Direct Endgame (Lean 4.34.1 Port)

Self-contained conditional formalization of the direct proof of OEIS A274721,
ported from `oeis-a274721-direct-main.lean` (Lean 4.33.1) to Lean 4.34.1 inside
`TwoBand.A274721`.

Unconditional results in this file, using only standard axioms
- Exact copies of `maxExp`, `a`, `A034939` matching `OMA.S_oeis_a274721`
  definitionally.
- Reduction of `∀ n, 1 < n → a n = A034939 n ∨ a n = 5 ^ n - A034939 n`
  to excluding `13 ^ n ∣ k ^ 2 + 1` and `17 ^ n ∣ k ^ 2 + 1` for `k < 5 ^ n`
  and `n ≥ 5`.
- Direct verification for `n = 2, 3, 4` (`k = 7, 57, 182`).
- Finite exclusion for `5 ≤ n < 6000` at both `p = 13` (16 blocks) and `p = 17`
  (13 blocks), using 12 Newton doublings (precision `4096`), kernel-checked.
- Exclusion at `p = 13` for every `n ≥ 5` (Gaussian-integer Padé/beta-integral
  construction for `n ≥ 5600`).
- Prime-17 endgame for `n ≥ 6000` from `SpectralHeightBound17`, from
  `RealSpectralHeightBound17`, and from any linear real-logarithm bound
  `A * n * log 17 ≤ B * log (k ^ 2 + 1) + C` clearing the `n = 6000` margin.

Adapted from `oeis-a274721-direct-main.lean` (underlying reduction copyright
2026 Guillaume Baud and the Left to Solve contributors, SPDX-License-Identifier:
Apache-2.0, see `LICENSE-Left-to-Solve`).
-/

set_option autoImplicit false

namespace TwoBand.A274721

/-! ## 0. Target definitions matching `OMA.S_oeis_a274721` -/

/-- A051903(m): the largest exponent in the prime factorization of `m` (`0` for `m = 1`). -/
def maxExp (m : ℕ) : ℕ := m.primeFactors.sup m.factorization

/-- A274721(n): the least `k` such that `maxExp (k^2 + 1) = n`. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | maxExp (k ^ 2 + 1) = n}

/-- A034939(n): the smallest `k` such that `5^n` divides `k^2 + 1`. -/
noncomputable def A034939 (n : ℕ) : ℕ := sInf {k : ℕ | 5 ^ n ∣ k ^ 2 + 1}

/-! ## 1. Statement reduction to primes 13 and 17 -/

private lemma root_exists (n : ℕ) : ∃ k : ℕ, 5 ^ n ∣ k ^ 2 + 1 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := padicValNat.pow_add_pow (p := 5) (x := 4) (y := 1) (by decide)
    (by decide) (by decide) ((by decide : Odd 5).pow (n := n))
  simp only [one_pow, show 4 + 1 = 5 by rfl, padicValNat_self, padicValNat.prime_pow] at h
  refine ⟨2 ^ 5 ^ n, ?_⟩
  have he : (2 ^ 5 ^ n : ℕ) ^ 2 = 4 ^ 5 ^ n := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    rfl
  rw [he, (by decide : Nat.Prime 5).pow_dvd_iff_le_factorization (by positivity),
    Nat.factorization_def _ (by decide), h]
  omega

private lemma first_root (n : ℕ) : 5 ^ n ∣ A034939 n ^ 2 + 1 ∧ A034939 n < 5 ^ n := by
  obtain ⟨x, hx⟩ := root_exists n
  have hmod := ((Nat.mod_modEq x (5 ^ n)).pow 2).add_right 1
  have hx' := (hmod.dvd_iff (dvd_refl _)).2 hx
  let S := {y : ℕ | 5 ^ n ∣ y ^ 2 + 1}
  have hS : S.Nonempty := ⟨_, hx⟩
  exact ⟨Nat.sInf_mem hS, (Nat.sInf_le (s := S) hx').trans_lt (Nat.mod_lt _ (by positivity))⟩

private lemma not_five (n x : ℕ) (hn : 0 < n) (hx : 5 ^ n ∣ x ^ 2 + 1) : ¬5 ∣ x := by
  have hd : 5 ∣ x ^ 2 + 1 := (dvd_pow_self 5 hn.ne').trans hx
  rintro ⟨t, rfl⟩
  ring_nf at hd
  omega

private lemma other_root {p : ℕ} (n x : ℕ) (hx : x ≤ p ^ n) (hr : p ^ n ∣ x ^ 2 + 1) :
    p ^ n ∣ (p ^ n - x) ^ 2 + 1 := by
  rw [← Nat.modEq_zero_iff_dvd, Nat.modEq_iff_dvd] at hr ⊢
  push_cast [Nat.cast_sub hx] at hr ⊢
  have hp : (p : ℤ) ^ n ∣ (p : ℤ) ^ n * (2 * x - (p : ℤ) ^ n) := dvd_mul_right _ _
  have he : -(((p : ℤ)^n - (x : ℤ))^2 + 1) =
      -((x : ℤ)^2+1) + (p : ℤ)^n * (2*(x : ℤ)-(p : ℤ)^n) := by ring
  simpa only [zero_sub, he] using dvd_add hr hp

private lemma roots_compare (p n r x : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hn : 0 < n) (hxr : r ≤ x) (hr : p ^ n ∣ r ^ 2 + 1) (hx : p ^ n ∣ x ^ 2 + 1)
    (hxb : x < p ^ n) : x = r ∨ x = p ^ n - r := by
  have heq : r ^ 2 + 1 + (x - r) * (x + r) = x ^ 2 + 1 := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hxr
    simp
    ring
  have hd : p ^ n ∣ (x - r) * (x + r) := by
    exact (Nat.dvd_add_iff_right hr).mpr (heq ▸ hx)
  have hnot : ¬p ∣ r := by
    intro h
    have hsq : p ∣ r^2 := h.trans (dvd_pow_self r (by decide : 2 ≠ 0))
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right hsq).mpr ((dvd_pow_self p hn.ne').trans hr))
  by_cases h : p ∣ x - r
  · have hh : ¬p ∣ x + r := by
      intro hs
      have hdif := Nat.dvd_sub hs h
      rw [show x + r - (x - r) = 2 * r by omega] at hdif
      rcases hp.dvd_mul.mp hdif with h2 | hbad
      · exact hp2 ((Nat.prime_two.eq_one_or_self_of_dvd p h2).resolve_left hp.ne_one)
      · exact hnot hbad
    have hc := (hp.coprime_iff_not_dvd.mpr hh).pow_left n
    have hd' := hc.dvd_of_dvd_mul_right hd
    by_cases eq : x = r
    · exact Or.inl eq
    · have := Nat.le_of_dvd (by omega : 0 < x-r) hd'
      omega
  · have hc := (hp.coprime_iff_not_dvd.mpr h).pow_left n
    have hd' := hc.dvd_of_dvd_mul_left hd
    obtain ⟨c, hc⟩ := hd'
    have hrpos : r ≠ 0 := by rintro rfl; exact hnot (dvd_zero _)
    have hb : 0 < x + r := by omega
    have hm : 0 < p ^ n := pow_pos hp.pos n
    have hcl : c ≤ 1 := by
      by_contra! hlarge
      have := Nat.mul_le_mul_left (p ^ n) (show 2 ≤ c by omega)
      omega
    interval_cases c <;> simp_all
    omega

private lemma exact_root (n : ℕ) (hn : 0 < n) :
    ∃ u : ℕ, u < 5 ^ n ∧ 5 ^ n ∣ u ^ 2 + 1 ∧ ¬ 5 ^ (n+1) ∣ u ^ 2 + 1 := by
  let r := A034939 n
  let v := 5 ^ n - r
  obtain ⟨hr, hrb⟩ := first_root n
  have hv : 5 ^ n ∣ v ^ 2 + 1 := other_root n r hrb.le hr
  have hrv : r ≤ v := Nat.sInf_le (s := {y : ℕ | 5 ^ n ∣ y ^ 2 + 1}) hv
  have hnot := not_five n r hn hr
  have hvb : v < 5 ^ n := by dsimp [v]; omega
  by_cases hl : 5 ^ (n+1) ∣ r ^ 2 + 1
  · refine ⟨v, hvb, hv, ?_⟩
    intro hlv
    have he : r ^ 2 + 1 + (v - r) * (v + r) = v ^ 2 + 1 := by
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hrv
      rw [ht]
      simp
      ring
    have hdiff := (Nat.dvd_add_iff_right hl).mpr (show 5 ^ (n+1) ∣ r ^ 2 + 1 + (v-r)*(v+r) by rwa [he])
    have hsum : v + r = 5 ^ n := Nat.sub_add_cancel hrb.le
    rw [hsum, Nat.mul_comm (v-r), pow_succ] at hdiff
    have hh : 5 ∣ v - r := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 5 ^ n) hdiff
    have h5 : 5 ∣ 5 ^ n := dvd_pow_self 5 hn.ne'
    omega
  · exact ⟨r, hrb, hr, hl⟩

private lemma small_primes : ∀ p : ℕ, p < 25 → p.Prime →
    ∀ r : ℕ, r < p ^ 2 → p ^ 2 ∣ r ^ 2 + 1 → p = 5 ∨ p = 13 ∨ p = 17 := by
  decide +kernel

private lemma square_lt {n k : ℕ} (hn : 2 ≤ n) (hk : k < 5 ^ n) : k ^ 2 + 1 < 25 ^ n := by
  rw [show (25:ℕ) = 5 ^ 2 by norm_num, ← pow_mul, Nat.mul_comm 2, pow_mul]
  have hh : 1 < (5:ℕ)^n := one_lt_pow₀ (by decide) (by omega)
  nlinarith [Nat.mul_self_le_mul_self (show k + 1 ≤ 5 ^ n by omega)]

private lemma possible_prime {n k p : ℕ} (hn : 2 ≤ n) (hk : k < 5 ^ n)
    (hp : p.Prime) (hd : p ^ n ∣ k ^ 2 + 1) : p = 5 ∨ p = 13 ∨ p = 17 := by
  have hbound := square_lt hn hk
  have hp25 : p < 25 := by
    by_contra! hh
    have := Nat.pow_le_pow_left hh n
    have := Nat.le_of_dvd (by positivity : 0 < k ^ 2 + 1) hd
    omega
  have hd2 : p ^ 2 ∣ k ^ 2 + 1 := (pow_dvd_pow p (show 2 ≤ n by omega)).trans hd
  have hmo := (((Nat.mod_modEq k (p ^ 2)).pow 2).add_right 1).dvd_iff (dvd_refl _)
  exact small_primes p hp25 hp _ (Nat.mod_lt _ (pow_pos hp.pos 2)) (hmo.mpr hd2)

private lemma band_certificate {lo cap precision : ℕ} (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (R : ℕ) (bands : List (ℕ × ℕ)) (hR : p ^ precision ∣ R ^ 2 + 1)
    (htable : bands.all (fun b => decide (0 < b.1 ∧ b.1 ≤ precision ∧
      5 ^ b.2 ≤ R % p ^ b.1 ∧ 5 ^ b.2 ≤ p ^ b.1 - R % p ^ b.1)) = true)
    (hcover : ∀ n : ℕ, lo ≤ n → n ≤ cap → ∃ b ∈ bands, b.1 ≤ n ∧ n ≤ b.2) :
    ∀ n k : ℕ, lo ≤ n → n ≤ cap → k < 5 ^ n → ¬p ^ n ∣ k ^ 2 + 1 := by
  intro n k hn hcap hk hd
  obtain ⟨b, hb, hlo, hhi⟩ := hcover n hn hcap
  have ⟨hb0, hbcap, h1, h2⟩ := of_decide_eq_true (List.all_eq_true.mp htable b hb)
  let x := R % p ^ b.1
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 5) hhi
  have hkx : k < x := lt_of_lt_of_le (hk.trans_le hpow) h1
  have hx : p ^ b.1 ∣ x ^ 2 + 1 :=
    ((((Nat.mod_modEq R (p ^ b.1)).pow 2).add_right 1).dvd_iff (dvd_refl _)).mpr
      ((pow_dvd_pow p hbcap).trans hR)
  have hkroot := (pow_dvd_pow p hlo).trans hd
  rcases roots_compare p b.1 k x hp hp2 hb0 hkx.le hkroot hx (Nat.mod_lt _ (pow_pos hp.pos _))
    with hh | hh
  · omega
  · change 5 ^ b.2 ≤ p ^ b.1 - x at h2
    have hxlt : x < p ^ b.1 := Nat.mod_lt _ (pow_pos hp.pos _)
    omega

/-! ## 2. Finite certificate for 5 ≤ n < 6000 (12 Newton doublings) -/

set_option exponentiation.threshold 8000 in
private lemma certified_13 : ∀ n k : ℕ, 5 ≤ n → n ≤ 5999 →
    k < 5 ^ n → ¬ 13 ^ n ∣ k ^ 2 + 1 := by
  let lift := fun z : ℕ × ℕ => (z.1 ^ 2, (z.2 * (z.2 ^ 2 + 3) / 2) % (z.1 ^ 2))
  let R := (lift^[12] (13, 5)).2
  let bands : List (ℕ × ℕ) :=
    [(5, 7), (8, 9), (10, 15), (16, 23), (24, 37),
     (38, 58), (59, 93), (94, 149), (150, 238), (239, 379),
     (380, 604), (605, 962), (963, 1534), (1535, 2445), (2446, 3897),
     (3898, 5999)]
  apply band_certificate (precision := 4096) 13 (by decide) (by decide) R bands
  · decide +kernel
  · decide +kernel
  · intro n hn hcap
    simp [bands]
    omega

set_option exponentiation.threshold 8000 in
private lemma certified_17 : ∀ n k : ℕ, 5 ≤ n → n ≤ 5999 →
    k < 5 ^ n → ¬ 17 ^ n ∣ k ^ 2 + 1 := by
  let lift := fun z : ℕ × ℕ => (z.1 ^ 2, (z.2 * (z.2 ^ 2 + 3) / 2) % (z.1 ^ 2))
  let R := (lift^[12] (17, 4)).2
  let bands : List (ℕ × ℕ) :=
    [(5, 7), (8, 13), (14, 23), (24, 40), (41, 71),
     (72, 125), (126, 220), (221, 388), (389, 684), (685, 1204),
     (1205, 2119), (2120, 3731), (3732, 5999)]
  apply band_certificate (precision := 4096) 17 (by decide) (by decide) R bands
  · decide +kernel
  · decide +kernel
  · intro n hn hcap
    simp [bands]
    omega

/-- Unconditional exclusion of `13 ^ n ∣ k ^ 2 + 1` and `17 ^ n ∣ k ^ 2 + 1`
for all `5 ≤ n < 6000` and `k < 5 ^ n`. -/
theorem finite_exclusion {n k : ℕ} (hl : 5 ≤ n) (hn : n < 6000) (hk : k < 5 ^ n) :
    ¬ 13 ^ n ∣ k ^ 2 + 1 ∧ ¬ 17 ^ n ∣ k ^ 2 + 1 :=
  ⟨certified_13 n k hl (by omega) hk, certified_17 n k hl (by omega) hk⟩

private lemma max_lower_iff {n k t : ℕ} (hn : 2 ≤ n) (hk : k < 5 ^ n)
    (h13 : ¬13^n ∣ k^2+1) (h17 : ¬17^n ∣ k^2+1) (ht : n ≤ t) :
    t ≤ maxExp (k ^ 2 + 1) ↔ 5 ^ t ∣ k ^ 2 + 1 := by
  have ht0 : 0 < t := by omega
  have hnz : k ^ 2 + 1 ≠ 0 := by positivity
  rw [maxExp, Finset.le_sup_iff ht0]
  constructor
  · rintro ⟨p, hp, hval⟩
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hpt := (hp'.pow_dvd_iff_le_factorization hnz).mpr hval
    have hpn := (pow_dvd_pow p ht).trans hpt
    rcases possible_prime hn hk hp' hpn with rfl | rfl | rfl
    · exact hpt
    · exact (h13 hpn).elim
    · exact (h17 hpn).elim
  · intro hd
    have hp : Nat.Prime 5 := by decide
    have h5 := (dvd_pow_self 5 ht0.ne').trans hd
    exact ⟨5, Nat.mem_primeFactors.mpr ⟨hp, h5, hnz⟩,
      (hp.pow_dvd_iff_le_factorization hnz).mp hd⟩

private lemma inf_certificate (P : ℕ → Prop) (w : ℕ) (hw : P w) (hsmall : ∀ x < w, ¬ P x) :
    sInf {x : ℕ | P x} = w := by
  apply le_antisymm (Nat.sInf_le (s := {x | P x}) hw)
  by_contra! h
  exact hsmall _ h (Nat.sInf_mem (s := {x | P x}) ⟨w, hw⟩)

private lemma finite_case (n w : ℕ) (hn : 2 ≤ n) (hw : w < 5^n)
    (hr : 5 ^ n ∣ w ^ 2 + 1) (hrnext : ¬5^(n+1) ∣ w^2+1)
    (hr' : ∀ x < w, ¬5 ^ n ∣ x ^ 2 + 1)
    (hO : ∀ x ≤ w, ¬13^n ∣ x^2+1 ∧ ¬17^n ∣ x^2+1) : a n = A034939 n := by
  have hiff {x t : ℕ} (hx : x ≤ w) (ht : n ≤ t) :=
    max_lower_iff hn (hx.trans_lt hw) (hO x hx).1 (hO x hx).2 ht
  have hmin : maxExp (w^2+1) = n := by
    have := (hiff le_rfl le_rfl).mpr hr
    have := (hiff le_rfl (Nat.le_succ n)).not.mpr hrnext
    omega
  have hmin' : ∀ x < w, maxExp (x^2+1) ≠ n := by
    intro x hx he
    exact hr' x hx ((hiff hx.le le_rfl).mp he.ge)
  exact (inf_certificate (fun x => maxExp (x ^ 2 + 1) = n) w hmin hmin').trans
    (inf_certificate (fun x => 5 ^ n ∣ x ^ 2 + 1) w hr hr').symm

lemma root_case (n : ℕ) (hn : 2 ≤ n)
    (bound13 : ∀ k : ℕ, k < 5 ^ n → ¬13 ^ n ∣ k ^ 2 + 1)
    (bound17 : ∀ k : ℕ, k < 5 ^ n → ¬17 ^ n ∣ k ^ 2 + 1) :
    a n = A034939 n ∨ a n = 5 ^ n - A034939 n := by
  obtain ⟨u, hu, hroot, hexact⟩ := exact_root n (by omega)
  have hmu : maxExp (u ^ 2 + 1) = n := by
    have hlo := (max_lower_iff (by omega) hu (bound13 u hu) (bound17 u hu) le_rfl).mpr hroot
    have hhi := (max_lower_iff (by omega) hu (bound13 u hu) (bound17 u hu) (Nat.le_succ n)).not.mpr hexact
    omega
  let S := {y : ℕ | maxExp (y ^ 2 + 1) = n}
  have hmin : a n ≤ u := Nat.sInf_le (s := S) hmu
  have hs : maxExp (a n ^ 2 + 1) = n := Nat.sInf_mem (s := S) ⟨u, hmu⟩
  have hbound := lt_of_le_of_lt hmin hu
  have hx := (max_lower_iff (by omega) hbound (bound13 _ hbound) (bound17 _ hbound) le_rfl).mp hs.ge
  have hle : A034939 n ≤ a n := Nat.sInf_le (s := {y : ℕ | 5 ^ n ∣ y ^ 2 + 1}) hx
  exact roots_compare 5 n _ _ (by decide) (by decide) (by omega) hle (first_root n).1 hx hbound

/-- Unconditional proof of A274721 for every exponent `1 < n < 6000`. -/
theorem verified_to_5999 (n : ℕ) (hn : 1 < n) (hcap : n < 6000) :
    a n = A034939 n ∨ a n = 5 ^ n - A034939 n := by
  by_cases hlarge : 5 ≤ n
  · exact root_case n hn
      (fun k hk => certified_13 n k hlarge (by omega) hk)
      (fun k hk => certified_17 n k hlarge (by omega) hk)
  · left
    interval_cases n
    · apply finite_case 2 7 <;> decide +kernel
    · apply finite_case 3 57 <;> decide +kernel
    · apply finite_case 4 182 <;> decide +kernel

/-! ## 3. Unconditional exclusion at p = 13 for all n ≥ 5 -/

theorem thirteen_pade_margin {t : ℕ} (ht : 100 ≤ t) : 1 + 5^56 * t < 4^t := by
  induction t, ht using Nat.le_induction with
  | base => decide +kernel
  | succ t ht ih =>
    have h : 0 < t := by omega
    rw [pow_succ, Nat.mul_succ]
    omega

private theorem signed_root_thirteen {k : ℕ} (h : 13^4 ∣ k^2+1) :
    ∃ z : ℤ, z.natAbs = k ∧ z^2 = (k : ℤ)^2 ∧ (13^4 : ℤ) ∣ 239+z := by
  have hk : (13^4 : ℤ) ∣ (k:ℤ)^2+1 := by exact_mod_cast h
  have hd : (13^4 : ℤ) ∣ (239-(k:ℤ))*(239+k) := by
    rw [show (239-(k:ℤ))*(239+k) = (239^2+1)-((k:ℤ)^2+1) by ring]
    exact dvd_sub (by decide : (13^4 : ℤ) ∣ 239^2+1) hk
  have hp : Prime (13:ℤ) := by norm_num
  by_cases hplus : (13:ℤ) ∣ 239+(k:ℤ)
  · have hnot : ¬ (13:ℤ) ∣ 239-(k:ℤ) := by
      intro hminus
      have hh := dvd_add hminus hplus
      rw [show 239-(k:ℤ)+(239+k)=478 by ring] at hh
      exact (by decide : ¬ (13:ℤ) ∣ 478) hh
    have hc := (hp.irreducible.isCoprime_or_dvd _).resolve_right hnot
    exact ⟨k, by simp, rfl, hc.pow_left.dvd_of_dvd_mul_left hd⟩
  · have hc := (hp.irreducible.isCoprime_or_dvd _).resolve_right hplus
    exact ⟨-(k:ℤ), by simp, by ring, by simpa only [← sub_eq_add_neg] using hc.pow_left.dvd_of_dvd_mul_right hd⟩

/-- Two independent, suitably small Gaussian multiples of (239+i)^m exclude a root. -/
theorem exclude_thirteen_of_forms {m k : ℕ} (hm : 0 < m) (F G : GaussianInt)
    (hF : (⟨239, 1⟩ : GaussianInt)^m ∣ F) (hG : (⟨239, 1⟩ : GaussianInt)^m ∣ G)
    (hdet : F.re * G.im ≠ G.re * F.im)
    (hsmallF : F.re.natAbs + k * F.im.natAbs < 13^(4*m))
    (hsmallG : G.re.natAbs + k * G.im.natAbs < 13^(4*m)) : ¬13^(4*m) ∣ k^2+1 := by
  intro hroot
  let M := 13^(4*m)
  obtain ⟨z, hz, hzsq, hsign⟩ := signed_root_thirteen ((pow_dvd_pow 13 (by omega : 4 ≤ 4*m)).trans hroot)
  have hzdiv : (M : ℤ) ∣ z^2+1 := by
    rw [hzsq]
    exact_mod_cast hroot
  have hzr := (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mpr hzdiv
  push_cast at hzr
  let ev : GaussianInt →+* ZMod M := Zsqrtd.lift
    ⟨(z : ZMod M), by push_cast; linear_combination hzr⟩
  have hzero : ev ((⟨239, 1⟩ : GaussianInt)^m) = 0 := by
    rw [map_pow]
    simp only [ev, Zsqrtd.lift_apply_apply, Int.cast_ofNat, Int.cast_one, one_mul]
    have hpow := pow_dvd_pow_of_dvd hsign m
    rw [← pow_mul] at hpow
    have hzpow := (ZMod.intCast_zmod_eq_zero_iff_dvd ((239+z)^m) M).mpr (by exact_mod_cast hpow)
    push_cast at hzpow
    exact hzpow
  have kill (W : GaussianInt) (hW : (⟨239, 1⟩ : GaussianInt)^m ∣ W)
      (hs : W.re.natAbs + k * W.im.natAbs < M) : W.re + W.im*z = 0 := by
    have hw : ev W = 0 := by
      obtain ⟨q,hq⟩ := hW
      rw [hq, map_mul, hzero, zero_mul]
    have hd : (M : ℤ) ∣ W.re + W.im*z := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp
      push_cast
      exact hw
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
    have hh := Int.natAbs_add_le W.re (W.im*z)
    rw [Int.natAbs_mul, hz, Nat.mul_comm W.im.natAbs k] at hh
    exact hh.trans_lt hs
  have h1 := kill F hF hsmallF
  have h2 := kill G hG hsmallG
  apply hdet
  linear_combination G.im * h1 - F.im * h2

/-- The arithmetic data supplied by the two polynomials in the written argument. -/
def ThirteenPadePair (t : ℕ) : Prop :=
  ∃ F G : GaussianInt, F.re * G.im ≠ G.re * F.im ∧
    ∀ W ∈ [F, G], (⟨239, 1⟩ : GaussianInt)^(14*t) ∣ W ∧
      4^t * W.re.natAbs ≤ 13^(56*t) ∧
      4^t * 5^(56*t) * W.im.natAbs ≤ 5*t * 13^(56*t)

/-- Everything after the construction and estimates of the Padé pair. -/
theorem exclude_thirteen_of_pade_pairs (pairs : ∀ t ≥ 100, ThirteenPadePair t)
    {n k : ℕ} (hn : 5600 ≤ n) (hk : k < 5^n) : ¬13^n ∣ k^2+1 := by
  let t := n / 56
  have ht : 100 ≤ t := by dsimp [t]; omega
  have hlo : 56*t ≤ n := by dsimp [t]; omega
  have hhi : n ≤ 56*t+55 := by dsimp [t]; omega
  obtain ⟨F, G, hdet, hpair⟩ := pairs t ht
  have small (W : GaussianInt) (hm : W ∈ [F,G]) :
      W.re.natAbs + k * W.im.natAbs < 13^(56*t) := by
    obtain ⟨_, hA, hB⟩ := hpair W hm
    have hkb := hk.le.trans (Nat.pow_le_pow_right (by decide : 0 < 5) hhi)
    have hterm : 4^t * (k * W.im.natAbs) ≤ 5^55 * (5*t * 13^(56*t)) := calc
      _ ≤ 4^t * (5^(56*t+55) * W.im.natAbs) := by gcongr
      _ = 5^55 * (4^t * 5^(56*t) * W.im.natAbs) := by rw [pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ hB
    apply Nat.lt_of_mul_lt_mul_left (a := 4^t)
    rw [Nat.mul_add]
    calc
      _ ≤ _ := Nat.add_le_add hA hterm
      _ = (1 + 5^56 * t) * 13^(56*t) := by ring
      _ < 4^t * 13^(56*t) := Nat.mul_lt_mul_of_pos_right (thirteen_pade_margin ht) (by positivity)
  have he : 4*(14*t) = 56*t := by omega
  intro hroot
  apply exclude_thirteen_of_forms (m := 14*t) (by omega) F G
    (hpair F (by simp)).1 (hpair G (by simp)).1 hdet
  · rw [he]; exact small F (by simp)
  · rw [he]; exact small G (by simp)
  · exact (pow_dvd_pow 13 (he.trans_le hlo)).trans hroot

/-!
## Polynomial proof at 13

For q(T) = (T−x)(T−y) the moments integrate T^d q(T)^s from 0 to either
endpoint. Use d = 5t and d = 5t+1 at the same s = 9t. The recurrence in d
proves the determinant is nonzero. The beta integral gives an explicit
integer polynomial for each normalized moment. The two paths give different
bounds on the real and imaginary parts of the rows at x = 239+i and y = 239−i.
-/

namespace Pade

open Polynomial

private theorem hasPrimitive (p : ℂ[X]) : ∃ q : ℂ[X], derivative q = p := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    obtain ⟨q,hq⟩ := hp
    obtain ⟨s,hs⟩ := hr
    exact ⟨q+s, by simp [hq,hs]⟩
  | monomial n a =>
    refine ⟨monomial (n+1) (a / (n+1 : ℂ)), ?_⟩
    rw [derivative_monomial]
    congr 1
    simp [Nat.cast_add_one]
    field_simp

private noncomputable def primitive (p : ℂ[X]) : ℂ[X] := (hasPrimitive p).choose

private theorem primitive_spec (p : ℂ[X]) : derivative (primitive p) = p :=
  (hasPrimitive p).choose_spec

/-- Difference of endpoint values of an antiderivative. -/
noncomputable def edge (a b : ℂ) (p : ℂ[X]) : ℂ :=
  (primitive p).eval b - (primitive p).eval a

private theorem edge_of_deriv (a b : ℂ) {p q : ℂ[X]} (hq : derivative q = p) :
    edge a b p = q.eval b - q.eval a := by
  have hd : derivative (primitive p - q) = 0 := by simp [primitive_spec, hq]
  have hc := eq_C_of_derivative_eq_zero hd
  have he : (primitive p - q).eval a = (primitive p - q).eval b := by rw [hc]; simp
  simp only [eval_sub] at he
  unfold edge
  linear_combination -he

private theorem edge_add (a b : ℂ) (p q : ℂ[X]) :
    edge a b (p+q) = edge a b p + edge a b q := by
  rw [edge_of_deriv a b (q := primitive p + primitive q) (by simp [primitive_spec])]
  simp [edge]
  ring

private theorem edge_scale (a b c : ℂ) (p : ℂ[X]) :
    edge a b (C c * p) = c * edge a b p := by
  rw [edge_of_deriv a b (q := C c * primitive p) (by simp [primitive_spec])]
  simp [edge]
  ring

private noncomputable def quad (x y : ℂ) : ℂ[X] := (X - C x) * (X - C y)

private theorem deriv_quad (x y : ℂ) :
    derivative (quad x y) = 2*X - C (x+y) := by simp [quad]; ring

private theorem quad_identity (x y : ℂ) :
    (2*X-C (x+y))^2 = 4*quad x y + C ((x-y)^2) := by simp [quad]; ring

private theorem edge_between_ne {x y : ℂ} (hxy : x ≠ y) (s : ℕ) :
    edge y x (quad x y ^ s) ≠ 0 := by
  induction s with
  | zero =>
    rw [pow_zero, edge_of_deriv y x (q := X) (by simp)]
    simpa using sub_ne_zero.mpr hxy
  | succ s ih =>
    let q := quad x y
    let B : ℂ[X] := (2*X-C (x+y)) * q^(s+1)
    have hder : derivative B =
        C (4*(s:ℂ)+6) * q^(s+1) + C (((s:ℂ)+1)*(x-y)^2) * q^s := by
      dsimp [B]
      rw [derivative_mul, derivative_pow_succ]
      simp only [derivative_sub, derivative_mul, derivative_ofNat, zero_mul,
        derivative_X, mul_one, zero_add, derivative_C, sub_zero]
      change _ + _ * (_ * _ * derivative (quad x y)) = _
      rw [deriv_quad]
      simp only [map_add, map_sub, map_pow, map_mul, map_one, map_ofNat, pow_succ q]
      have hi := quad_identity x y
      change _ = 4*q + _ at hi
      simp only [map_add, map_sub, map_pow] at hi
      linear_combination (C (s:ℂ)+1)*q^s * hi
    have hzero : (edge y x (derivative B)) = 0 := by
      rw [edge_of_deriv y x rfl]
      simp [B,q,quad]
    rw [hder, edge_add, edge_scale, edge_scale] at hzero
    intro h
    change edge y x (q^(s+1)) = 0 at h
    rw [h, mul_zero, zero_add] at hzero
    exact (mul_ne_zero (mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero s)
      (pow_ne_zero _ (sub_ne_zero.mpr hxy))) ih) hzero

private noncomputable def moment (x y z : ℂ) (s d : ℕ) :=
  edge 0 z (X^d * quad x y ^ s)

/-- Integrating the derivative of T^(d+1) q^(s+1) gives a two-step recurrence
for both endpoints. Its last coefficient is nonzero when x and y are nonzero. -/
private theorem endpoint_rec {x y z : ℂ} (hz : z = x ∨ z = y) (s d : ℕ) :
    ((d:ℂ)+2*s+3) * moment x y z s (d+2) =
      (x+y)*(d+s+2) * moment x y z s (d+1) -
      (x*y)*(d+1) * moment x y z s d := by
  let q := quad x y
  let B : ℂ[X] := X^(d+1)*q^(s+1)
  have he : edge 0 z (derivative B) = 0 := by
    rw [edge_of_deriv 0 z rfl]
    rcases hz with rfl | rfl <;> simp [B,q,quad]
  have hd : derivative B =
      C ((d:ℂ)+2*s+3) * (X^(d+2)*q^s) +
      C (-((x+y)*(d+s+2))) * (X^(d+1)*q^s) +
      C ((x*y)*(d+1)) * (X^d*q^s) := by
    dsimp [B]
    rw [derivative_mul, derivative_pow_succ, derivative_pow_succ]
    simp only [derivative_X, mul_one, map_add, map_neg, map_mul, map_one, map_ofNat,
      pow_succ]
    rw [show derivative q = 2*X-C (x+y) from deriv_quad x y]
    dsimp [q,quad]
    simp only [map_add]
    ring
  rw [hd, edge_add, edge_add, edge_scale, edge_scale, edge_scale] at he
  unfold moment
  change _ * edge 0 z (X^(d+2)*q^s) = _
  linear_combination he

private theorem endpoint_initial {x y z : ℂ} (hz : z = x ∨ z = y) (s : ℕ) :
    (2*((s:ℂ)+1)) * moment x y z s 1 -
    (((s:ℂ)+1)*(x+y)) * moment x y z s 0 = -(x*y)^(s+1) := by
  let q := quad x y
  have he : edge 0 z (derivative (q^(s+1))) = -(x*y)^(s+1) := by
    rw [edge_of_deriv 0 z rfl]
    rcases hz with rfl | rfl <;> simp [q,quad]
  have hd : derivative (q^(s+1)) =
      C (2*((s:ℂ)+1)) * (X^1*q^s) + C (-(((s:ℂ)+1)*(x+y))) * (X^0*q^s) := by
    rw [derivative_pow_succ]
    simp only [map_mul, map_add, map_one, map_ofNat, map_neg, pow_one, pow_zero, one_mul]
    change _ * derivative (quad x y) = _
    rw [deriv_quad]
    simp only [map_add]
    ring
  rw [hd, edge_add, edge_scale, edge_scale] at he
  unfold moment
  linear_combination he

/-- Adjacent polynomial moments at the conjugate endpoints give independent rows. -/
private theorem moment_determinant {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y)
    (s d : ℕ) :
    moment x y x s d * moment x y y s (d+1) ≠
      moment x y y s d * moment x y x s (d+1) := by
  induction d with
  | zero =>
    have hx0 := endpoint_initial (Or.inl rfl : x = x ∨ x = y) s
    have hy0 := endpoint_initial (Or.inr rfl : y = x ∨ y = y) s
    intro bad
    have hprod : (x*y)^(s+1) * (moment x y x s 0 - moment x y y s 0) = 0 := by
      linear_combination moment x y x s 0 * hy0 - moment x y y s 0 * hx0 -
        2*((s:ℂ)+1) * bad
    have hh := (mul_eq_zero.mp hprod).resolve_left (pow_ne_zero _ (mul_ne_zero hx hy))
    apply edge_between_ne hxy s
    simpa [moment,edge] using hh
  | succ d ih =>
    have hx' := endpoint_rec (Or.inl rfl : x = x ∨ x = y) s d
    have hy' := endpoint_rec (Or.inr rfl : y = x ∨ y = y) s d
    intro bad
    have hprod : (x*y*((d:ℂ)+1)) *
        (moment x y x s d * moment x y y s (d+1) -
         moment x y y s d * moment x y x s (d+1)) = 0 := by
      linear_combination moment x y y s (d+1) * hx' - moment x y x s (d+1) * hy' +
        ((d:ℂ)+2*s+3) * bad
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero hx hy) (by exact_mod_cast Nat.succ_ne_zero d))
      (sub_ne_zero.mpr ih)) hprod

private theorem edge_beta (x : ℂ) (a b : ℕ) :
    ((a+b+1).factorial : ℂ) * edge 0 x (X^a*(C x - X)^b) =
      (a.factorial : ℂ) * b.factorial * x^(a+b+1) := by
  induction b generalizing a with
  | zero =>
    have h := edge_of_deriv 0 x (q := (X^(a+1) : ℂ[X])) rfl
    simp only [derivative_pow_succ, derivative_X, mul_one] at h
    change edge 0 x (C ((a:ℂ)+1) * X^a) = _ at h
    rw [edge_scale] at h
    simp at h
    simp [Nat.factorial_succ]
    linear_combination (a.factorial:ℂ) * h
  | succ b ih =>
    let f : ℂ[X] := C x - X
    have h := edge_of_deriv 0 x (q := X^(a+1)*f^(b+1)) rfl
    have hd : derivative (X^(a+1)*f^(b+1)) =
        C ((a:ℂ)+1) * (X^a*f^(b+1)) +
        C (-((b:ℂ)+1)) * (X^(a+1)*f^b) := by
      rw [derivative_mul, derivative_pow_succ, derivative_pow_succ]
      simp [f]
      ring
    rw [hd, edge_add, edge_scale, edge_scale] at h
    have hbnd : (eval x (X^(a+1)*f^(b+1)) - eval 0 (X^(a+1)*f^(b+1))) = 0 := by simp [f]
    rw [hbnd] at h
    have hh := ih (a+1)
    rw [show (a+1)+b+1 = a+(b+1)+1 by omega, Nat.factorial_succ a] at hh
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.factorial_succ b] at hh ⊢
    change _ * edge 0 x (X^a*f^(b+1)) = _
    apply mul_left_cancel₀ (a := (a:ℂ)+1) (by exact_mod_cast Nat.succ_ne_zero a)
    linear_combination ((a+(b+1)+1).factorial:ℂ) * h + ((b:ℂ)+1)*hh

private theorem edge_sum {ι : Type*} (S : Finset ι) (f : ι → ℂ[X]) (a b : ℂ) :
    edge a b (∑ i ∈ S, f i) = ∑ i ∈ S, edge a b (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, eval_zero, sub_zero] using
      (edge_of_deriv a b (q := 0) (p := 0) (by simp))
  | insert i S hi ih => simp [hi, edge_add, ih]

private noncomputable def scale (d s : ℕ) : ℂ :=
  ((d+2*s+1).factorial : ℂ) / (d.factorial*s.factorial*s.factorial)

private theorem factorial_ne (k : ℕ) : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k

private theorem scale_ne (d s : ℕ) : scale d s ≠ 0 := by unfold scale; exact div_ne_zero (factorial_ne _) (mul_ne_zero (mul_ne_zero (factorial_ne _) (factorial_ne _)) (factorial_ne _))

/-- An integer-coefficient expression for a normalized polynomial moment. -/
def row {R : Type*} [CommRing R] (x y : R) (d s : ℕ) : R :=
  x^(d+s+1) * ∑ i ∈ Finset.range (s+1),
    ((d+2*s+1).choose (s-i) : R) * ((d+i).choose i : R) * x^i * (-y)^(s-i)

/-- The factor (−1)^s changes (T−x)^s into (x−T)^s for the beta integral. -/
private theorem signed_moment (x y : ℂ) (d s : ℕ) :
    (-1:ℂ)^s * moment x y x s d =
      edge 0 x (X^d * (C x-X)^s * (X-C y)^s) := by
  unfold moment
  rw [←edge_scale, map_pow, map_neg, map_one, quad, mul_pow]
  rw [show C x-X = (-1:ℂ[X])*(X-C x) by ring, mul_pow]
  congr 1
  ring

private theorem scale_beta (x : ℂ) {d s i : ℕ} (hi : i ≤ s) :
    scale d s * (s.choose i : ℂ) * edge 0 x (X^(d+i)*(C x-X)^s) =
    ((d+2*s+1).choose (s-i) : ℂ) * ((d+i).choose i : ℂ) * x^(d+i+s+1) := by
  have hc1 := Nat.choose_mul_factorial_mul_factorial hi
  have hc2 := Nat.choose_mul_factorial_mul_factorial (show s-i ≤ d+2*s+1 by omega)
  have hc3 := Nat.choose_mul_factorial_mul_factorial (show i ≤ d+i by omega)
  rw [show d+2*s+1-(s-i) = d+i+s+1 by omega] at hc2
  rw [show d+i-i=d by omega] at hc3
  have h1 : (s.choose i:ℂ) = s.factorial / ((i.factorial:ℂ)*(s-i).factorial) := by
    apply (eq_div_iff (mul_ne_zero (factorial_ne _) (factorial_ne _))).mpr
    exact_mod_cast (show s.choose i*(i.factorial*(s-i).factorial) = s.factorial by simpa [mul_assoc] using hc1)
  have h2 : ((d+2*s+1).choose (s-i):ℂ) = (d+2*s+1).factorial /
      (((s-i).factorial:ℂ)*(d+i+s+1).factorial) := by
    apply (eq_div_iff (mul_ne_zero (factorial_ne _) (factorial_ne _))).mpr
    exact_mod_cast (by simpa [mul_assoc] using hc2 :
      (d+2*s+1).choose (s-i)*((s-i).factorial*(d+i+s+1).factorial) = _)
  have h3 : ((d+i).choose i:ℂ) = (d+i).factorial / ((i.factorial:ℂ)*d.factorial) := by
    apply (eq_div_iff (mul_ne_zero (factorial_ne _) (factorial_ne _))).mpr
    exact_mod_cast (by simpa [mul_assoc] using hc3 : (d+i).choose i*(i.factorial*d.factorial) = _)
  have hb := edge_beta x (d+i) s
  have he : edge 0 x (X^(d+i)*(C x-X)^s) = _ / ((d+i+s+1).factorial:ℂ) :=
    (eq_div_iff (factorial_ne _)).mpr ((mul_comm ..).trans hb)
  rw [h1,h2,h3,scale,he]
  have frac (N A B J K H T Z : ℂ) (hA : A ≠ 0) (hB : B ≠ 0) (hJ : J ≠ 0)
      (hK : K ≠ 0) (hT : T ≠ 0) :
      N/(A*B*B) * (B/(J*K)) * (H*B*Z/T) = N/(K*T)*(H/(J*A))*Z := by
    field_simp
  exact frac _ _ _ _ _ _ _ _ (factorial_ne _) (factorial_ne _) (factorial_ne _) (factorial_ne _) (factorial_ne _)

theorem row_eq_moment (x y : ℂ) (d s : ℕ) :
    row x y d s = scale d s * ((-1:ℂ)^s * moment x y x s d) := by
  rw [signed_moment, sub_eq_add_neg X (C y), add_pow, Finset.mul_sum, edge_sum, Finset.mul_sum,
    row, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hpol : (X^d * (C x-X)^s) * (X^i * (-C y)^(s-i) * (s.choose i : ℂ[X])) =
      C ((-y)^(s-i)*(s.choose i : ℂ)) * (X^(d+i)*(C x-X)^s) := by
    simp only [map_mul,map_pow,map_neg,map_natCast,pow_add]
    ring
  rw [hpol,edge_scale]
  have hi' : i ≤ s := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hh := scale_beta x (d := d) hi'
  rw [show x^(d+i+s+1)=x^(d+s+1)*x^i by rw [←pow_add]; congr 1; omega] at hh
  linear_combination - ((-y)^(s-i)) * hh

private theorem moment_swap (x y z : ℂ) (s d : ℕ) :
    moment y x z s d = moment x y z s d := by simp only [moment, quad, mul_comm (X - C y) (X - C x)]

theorem row_determinant {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) (d s : ℕ) :
    row x y d s * row y x (d+1) s ≠ row y x d s * row x y (d+1) s := by
  intro h
  simp only [row_eq_moment, moment_swap x y] at h
  have hn := sub_ne_zero.mpr (moment_determinant hx hy hxy s d)
  have hc : scale d s * scale (d+1) s * ((-1:ℂ)^s)^2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (scale_ne d s) (scale_ne (d+1) s)) (by simp)
  apply (mul_ne_zero hc hn)
  linear_combination h

private theorem row_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x y : R) (d s : ℕ) :
    f (row x y d s) = row (f x) (f y) d s := by simp [row]

/-- At Gaussian conjugate endpoints these are independent integer rows. -/
theorem gaussian_rows {z : GaussianInt} (hz : (z:ℂ) ≠ 0)
    (hne : (z:ℂ) ≠ (star z : GaussianInt)) (d s : ℕ) :
    let F := row z (star z) d s
    let G := row z (star z) (d+1) s
    F.re * G.im ≠ G.re * F.im := by
  dsimp only
  let F := row z (star z) d s
  let G := row z (star z) (d+1) s
  intro bad
  change F.re * G.im = G.re * F.im at bad
  have hb : F * star G = star F * G := by
    apply Zsqrtd.ext <;> simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star]
    · ring
    · linear_combination -2 * bad
  have hs (e : ℕ) : star (row z (star z) e s) = row (star z) z e s := by
    simpa only [starRingEnd_apply, star_star] using row_map (starRingEnd GaussianInt) z (star z) e s
  change row z (star z) d s * star (row z (star z) (d+1) s) =
    star (row z (star z) d s) * row z (star z) (d+1) s at hb
  rw [hs,hs] at hb
  have he := congrArg GaussianInt.toComplex hb
  simp only [map_mul,row_map] at he
  exact row_determinant hz (by simpa [GaussianInt.toComplex_star] using hz) hne d s he

private theorem edge_bound (a b : ℂ) (p : ℂ[X]) (M : ℝ)
    (bound : ∀ u ∈ Set.Icc (0:ℝ) 1, ‖p.eval (a + (u:ℂ)*(b-a))‖ ≤ M) :
    ‖edge a b p‖ ≤ ‖b-a‖ * M := by
  let ray := fun u : ℝ => a + (u:ℂ)*(b-a)
  have hdr (u : ℝ) : HasDerivAt ray (b-a) u := by
    have hr : HasDerivAt (fun v : ℝ => (v:ℂ)) 1 u := by simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using! Complex.ofRealCLM.hasDerivAt (x := u)
    simpa [ray] using (hr.mul_const (b-a)).const_add a
  have hd (u : ℝ) : HasDerivAt (fun v => (primitive p).eval (ray v)) ((b-a)*p.eval (ray u)) u := by
    simpa only [smul_eq_mul, primitive_spec, Function.comp_def] using
      ((primitive p).hasDerivAt (ray u)).scomp u (hdr u)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (fun u _ => hd u) (by apply Continuous.intervalIntegrable; unfold ray; fun_prop)
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
    (f := fun u => (b-a)*p.eval (ray u)) (C := ‖b-a‖*M) (by
      intro u hu
      rw [Set.uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hu
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (bound u ⟨hu.1.le,hu.2⟩) (norm_nonneg _))
  rw [he] at hn
  simpa [ray,edge] using hn

private theorem segment_norm (a b : ℂ) {R u : ℝ} (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R)
    (hu : 0 ≤ u) (hu' : u ≤ 1) : ‖a+(u:ℂ)*(b-a)‖ ≤ R := by
  rw [show a+(u:ℂ)*(b-a) = ((1-u:ℝ):ℂ)*a+(u:ℂ)*b by push_cast; ring]
  refine (norm_add_le ..).trans ?_
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu,abs_of_nonneg (sub_nonneg.mpr hu')]
  nlinarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu'), mul_le_mul_of_nonneg_left hb hu]

private theorem weight_bound {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1) (t e : ℕ) :
    u^(5*t+e)*(1-u)^(9*t) ≤ (1/5184:ℝ)^t := by
  have h1 : u*(1-u) ≤ 1/4 := by nlinarith [sq_nonneg (2*u-1)]
  have h2 : u*(1-u)^2 ≤ 1/6 := by nlinarith [mul_nonneg (sq_nonneg (3*u-1)) (by linarith : 0 ≤ 4-3*u)]
  have hbase : u^5*(1-u)^9 ≤ 1/5184 := calc
    _ = (u*(1-u))*(u*(1-u)^2)^4 := by ring
    _ ≤ (1/4)*(1/6:ℝ)^4 := by gcongr
    _ = _ := by norm_num
  have hwe : u^e ≤ 1 := pow_le_one₀ hu hv
  calc
    _ = (u^5*(1-u)^9)^t*u^e := by rw [mul_pow,←pow_mul,←pow_mul,pow_add]; ring
    _ ≤ (1/5184:ℝ)^t*1 := by gcongr
    _ = _ := mul_one _

private theorem moment_size {x y : ℂ} (hx : ‖x‖ ≤ 240) (hy : ‖y‖ ≤ 240) (hxy : ‖x-y‖ ≤ 240)
    (t e : ℕ) :
    ‖moment x y x (9*t) (5*t+e)‖ ≤ 240^(23*t+e+1)*(1/5184:ℝ)^t := by
  unfold moment
  apply (edge_bound 0 x _ (240^(23*t+e)*(1/5184:ℝ)^t) ?_).trans
  · rw [sub_zero,pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ 240^(23*t+e)*(1/5184:ℝ)^t)]
  intro u hu
  obtain ⟨h0,h1⟩ := hu
  have hseg := segment_norm (-y) (x-y) (by simpa using hy) hxy h0 h1
  rw [show -y+(u:ℂ)*(x-y- -y) = (u:ℂ)*x-y by ring] at hseg
  simp only [eval_mul,eval_pow,eval_X,quad, eval_sub,eval_C,sub_zero,zero_add,norm_mul,norm_pow]
  rw [show (u:ℂ)*x-x= -(((1-u:ℝ):ℂ)*x) by push_cast; ring,norm_neg,norm_mul]
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h0,abs_of_nonneg (sub_nonneg.mpr h1)]
  calc
    _ ≤ (u*240)^(5*t+e)*(((1-u)*240)*240)^(9*t) := by gcongr
    _ = (u^(5*t+e)*(1-u)^(9*t))*240^(23*t+e) := by
      rw [mul_pow,mul_pow,mul_pow]
      rw [show 23*t+e = (5*t+e)+(9*t)+(9*t) by omega,pow_add,pow_add]; ring
    _ ≤ _ := by rw [mul_comm (240^_) ((1/5184:ℝ)^t)]; exact
        mul_le_mul_of_nonneg_right (weight_bound h0 h1 t e) (by positivity : (0:ℝ) ≤ 240^(23*t+e))

private theorem moment_difference_size {x y : ℂ} (hx : ‖x‖ ≤ 240) (hy : ‖y‖ ≤ 240)
    (hxy : ‖x-y‖ = 2) (d s : ℕ) :
    ‖moment x y x s d - moment x y y s d‖ ≤ 2*240^d := by
  have he : moment x y x s d - moment x y y s d = edge y x (X^d*quad x y^s) := by
    simp [moment,edge]
  rw [he, ←hxy]
  apply edge_bound
  intro u hu
  obtain ⟨h0,h1⟩ := hu
  have hs := segment_norm y x hy hx h0 h1
  simp only [eval_mul,eval_pow,eval_X,quad,eval_sub,eval_C,norm_mul,norm_pow]
  rw [show y+(u:ℂ)*(x-y)-x = -(((1-u:ℝ):ℂ)*(x-y)) by push_cast; ring,
    show y+(u:ℂ)*(x-y)-y = (u:ℂ)*(x-y) by ring,norm_neg,norm_mul,norm_mul,hxy]
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h0,abs_of_nonneg (sub_nonneg.mpr h1)]
  have hq : (1-u)*2*(u*2) ≤ 1 := by nlinarith [sq_nonneg (2*u-1)]
  have hp : ((1-u)*2*(u*2))^s ≤ 1 := pow_le_one₀
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr h1) (by norm_num)) (mul_nonneg h0 (by norm_num))) hq
  calc
    ‖y+(u:ℂ)*(x-y)‖^d * ((1-u)*2*(u*2))^s ≤ 240^d * 1 :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hs d) hp (pow_nonneg (by positivity) _) (by positivity)
    _ = _ := mul_one _

/-- Bound a binomial coefficient by keeping one term of the binomial expansion. -/
private theorem choose_term (a b k l : ℕ) :
    (k+l).choose k * a^k * b^l ≤ (a+b)^(k+l) := by
  rw [add_pow]
  have h := Finset.single_le_sum (s := Finset.range (k+l+1))
    (f := fun i => a^i*b^(k+l-i)*(k+l).choose i) (fun i _ => Nat.zero_le _)
    (Finset.mem_range.mpr (by omega : k < k+l+1))
  simpa only [Nat.cast_id, Nat.add_sub_cancel_left, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h

private theorem scale_counts (d s : ℕ) :
    ((d+2*s+1)*(d+s).choose d*(d+2*s).choose (d+s)) *
      (d.factorial*s.factorial*s.factorial) = (d+2*s+1).factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial (show d ≤ d+s by omega)
  rw [show d+s-d=s by omega] at h
  have h' := Nat.choose_mul_factorial_mul_factorial (show d+s ≤ d+2*s by omega)
  rw [show d+2*s-(d+s)=s by omega] at h'
  rw [Nat.factorial_succ]
  calc
    _ = (d+2*s+1)*((d+2*s).choose (d+s)*((d+s).choose d*d.factorial*s.factorial)*s.factorial) := by ring
    _ = _ := by rw [h,h']

private noncomputable def growth : ℝ := 23^23 / (5^5*9^18)

private theorem choose_growth (t : ℕ) :
    (((14*t).choose (5*t):ℕ):ℝ)*((23*t).choose (14*t):ℝ) ≤ growth^t := by
  have h1 := choose_term 5 9 (5*t) (9*t)
  have h2 := choose_term 14 9 (14*t) (9*t)
  rw [show 5*t+9*t = 14*t by omega] at h1
  rw [show 14*t+9*t = 23*t by omega] at h2
  have h := Nat.mul_le_mul h1 h2
  have hcut : (14*t).choose (5*t)*(23*t).choose (14*t)*(5^(5*t)*9^(9*t)*9^(9*t)) ≤ 23^(23*t) := by
    apply Nat.le_of_mul_le_mul_right (c := 14^(14*t)) _ (by positivity)
    convert h using 1 <;> ring
  unfold growth
  rw [div_pow, le_div_iff₀ (by positivity)]
  have he : (5^5*9^18:ℕ)^t = 5^(5*t)*9^(9*t)*9^(9*t) := by
    rw [mul_pow,←pow_mul,←pow_mul,show 18*t=9*t+9*t by omega,pow_add]; ring
  rw [←pow_mul]
  exact_mod_cast (he ▸ hcut : (14*t).choose (5*t)*(23*t).choose (14*t)*(5^5*9^18)^t ≤ 23^(23*t))

private theorem margin_geometric {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) (hr' : r ≤ 5/6)
    (base : c*(23*100+1)*r^100 ≤ 1) {t : ℕ} (ht : 100 ≤ t) :
    c*(23*(t:ℝ)+1)*r^t ≤ 1 := by
  induction t, ht using Nat.le_induction with
  | base => exact base
  | succ t ht ih =>
    have h' : (100:ℝ) ≤ t := by exact_mod_cast ht
    have hh : (23*((t:ℝ)+1)+1)*r ≤ 23*t+1 := by
      nlinarith [mul_nonneg (by positivity : 0 ≤ 23*((t:ℝ)+1)+1) (sub_nonneg.mpr hr')]
    rw [Nat.cast_succ, pow_succ]
    calc
      _ = c*((23*((t:ℝ)+1)+1)*r)*r^t := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hc) (pow_nonneg hr t)).trans ih

private theorem size_margins {t : ℕ} (ht : 100 ≤ t) :
    (5*240^2)*(23*(t:ℝ)+1)*(4/5:ℝ)^t ≤ 1 ∧
    (5*240)*(23*(t:ℝ)+1)*(5/6:ℝ)^t ≤ 1 := by
  constructor <;> apply margin_geometric (by norm_num) (by norm_num) (by norm_num) _ ht <;> norm_num

private theorem scale_counts_eq (d s : ℕ) :
    ‖scale d s‖ = (((d+2*s+1)*(d+s).choose d*(d+2*s).choose (d+s) : ℕ):ℝ) := by
  have hh : scale d s = ((d+2*s+1)*(d+s).choose d*(d+2*s).choose (d+s) : ℕ) := by
    unfold scale
    apply (div_eq_iff (mul_ne_zero (mul_ne_zero (factorial_ne _) (factorial_ne _)) (factorial_ne _))).mpr
    exact_mod_cast (scale_counts d s).symm
  rw [hh,Complex.norm_natCast]

private theorem scale_succ (d s : ℕ) : ((d:ℝ)+1)*‖scale (d+1) s‖ =
    ((d:ℝ)+2*s+2)*‖scale d s‖ := by
  have h : ((d:ℂ)+1)*scale (d+1) s = ((d:ℂ)+2*s+2)*scale d s := by
    unfold scale
    rw [show (d+1)+2*s+1 = (d+2*s+1)+1 by omega, Nat.factorial_succ (d+2*s+1), Nat.factorial_succ d]
    push_cast
    field_simp [factorial_ne d, factorial_ne s, show (d:ℂ)+1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero d]
    ring
  have hh := congrArg norm h
  have h1 : (d:ℂ)+1 = ((d+1:ℕ):ℂ) := by push_cast; ring
  have h2 : (d:ℂ)+2*s+2 = ((d+2*s+2:ℕ):ℂ) := by push_cast; ring
  rw [h1,h2] at hh
  rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast] at hh
  exact_mod_cast hh

private theorem scale_bound (t e : ℕ) (he : e ≤ 1) :
    ‖scale (5*t+e) (9*t)‖ ≤ 5*(23*(t:ℝ)+1)*growth^t := by
  have h0 : ‖scale (5*t) (9*t)‖ ≤ (23*(t:ℝ)+1)*growth^t := by
    rw [scale_counts_eq,show 5*t+2*(9*t) = 23*t by omega,show 5*t+9*t = 14*t by omega]
    push_cast
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (choose_growth t) (by positivity)
  have hc : ‖scale (5*t+1) (9*t)‖ ≤ 5*‖scale (5*t) (9*t)‖ := by
    have hh := scale_succ (5*t) (9*t)
    push_cast at hh
    apply le_of_mul_le_mul_left (a := 5*(t:ℝ)+1) _ (by positivity)
    rw [hh]
    nlinarith [mul_nonneg (show 0 ≤ 2*(t:ℝ)+3 by positivity) (norm_nonneg (scale (5*t) (9*t)))]
  interval_cases e
  · simpa only [add_zero] using h0.trans (by nlinarith [norm_nonneg (scale (5*t) (9*t))] :
      (23*(t:ℝ)+1)*growth^t ≤ 5*(23*(t:ℝ)+1)*growth^t)
  · exact hc.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h0 (by norm_num : (0:ℝ) ≤ 5))

private noncomputable def seed13 : GaussianInt := ⟨239,1⟩

private theorem seed13_bounds :
    ‖(seed13:ℂ)‖ ≤ 240 ∧ ‖((star seed13:GaussianInt):ℂ)‖ ≤ 240 ∧
    ‖(seed13:ℂ) - (star seed13:GaussianInt)‖ = 2 := by
  have hx : (seed13:ℂ) = ⟨239,1⟩ := by rw [GaussianInt.toComplex_def₂]; norm_num [seed13]
  have hy : ((star seed13:GaussianInt):ℂ) = ⟨239,-1⟩ := by rw [GaussianInt.toComplex_def₂]; norm_num [seed13]
  rw [hx,hy]
  have hdist : (⟨239,1⟩:ℂ)-⟨239,-1⟩=2*Complex.I := by apply Complex.ext <;> norm_num
  rw [hdist,norm_mul,Complex.norm_I, mul_one]
  constructor
  · rw [Complex.norm_def]; norm_num [Complex.normSq_apply,Real.sqrt_le_iff]
  constructor
  · rw [Complex.norm_def]; norm_num [Complex.normSq_apply,Real.sqrt_le_iff]
  · norm_num

/-- The path from 0 to x bounds the real part. The segment between conjugate
endpoints bounds twice the imaginary part and has length two. -/
private theorem row_at_seed {t e : ℕ} (ht : 100 ≤ t) (he : e ≤ 1) :
    let F := row seed13 (star seed13) (5*t+e) (9*t)
    4^t * F.re.natAbs ≤ 13^(56*t) ∧
      4^t * 5^(56*t) * F.im.natAbs ≤ 13^(56*t) := by
  let d := 5*t+e
  let s := 9*t
  let F := row seed13 (star seed13) d s
  let x : ℂ := seed13
  let y : ℂ := (star seed13 : GaussianInt)
  let c := scale d s * (-1:ℂ)^s
  obtain ⟨hx,hy,hxy⟩ := seed13_bounds
  have normc : ‖c‖ = ‖scale d s‖ := by simp [c,norm_pow]
  have hF : (F:ℂ) = c * moment x y x s d := by
    change GaussianInt.toComplex (row ..) = _
    rw [row_map,row_eq_moment]; simp [c,x,y,mul_assoc]
  have hG : ((star F:GaussianInt):ℂ) = c * moment x y y s d := by
    have hh := row_map (starRingEnd GaussianInt) seed13 (star seed13) d s
    simp only [starRingEnd_apply, star_star] at hh
    change GaussianInt.toComplex (star (row ..)) = _
    rw [hh,row_map,row_eq_moment,moment_swap x y]
    simp [c,x,y,mul_assoc]
  have hnormA : (F.re.natAbs:ℝ) ≤ ‖c‖*(240^(23*t+e+1)*(1/5184:ℝ)^t) := by
    have hh := Complex.abs_re_le_norm (F:ℂ)
    rw [←GaussianInt.intCast_re] at hh
    rw [hF,norm_mul] at hh
    rw [Nat.cast_natAbs,Int.cast_abs]
    refine hh.trans ?_
    exact mul_le_mul_of_nonneg_left (moment_size hx hy (by linarith : ‖x-y‖ ≤ 240) t e) (norm_nonneg _)
  have hnormB : (F.im.natAbs:ℝ) ≤ ‖c‖*240^d := by
    have hh := Complex.abs_im_le_norm ((F:ℂ)-(star F:GaussianInt))
    have hi : ((F:ℂ)-(star F:GaussianInt)).im = 2*(F.im:ℝ) := by
      rw [Complex.sub_im,GaussianInt.toComplex_star,Complex.conj_im,←GaussianInt.intCast_im]; ring
    rw [hi,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),hF,hG,←mul_sub,norm_mul] at hh
    have hb := moment_difference_size hx hy hxy d s
    have h : |(F.im:ℝ)| ≤ ‖c‖*240^d := by nlinarith [mul_le_mul_of_nonneg_left hb (norm_nonneg c)]
    simpa only [Nat.cast_natAbs,Int.cast_abs] using h
  rw [normc] at hnormA hnormB
  have sc := scale_bound t e he
  have hA := hnormA.trans (mul_le_mul_of_nonneg_right sc (by positivity))
  have hB := hnormB.trans (mul_le_mul_of_nonneg_right sc (by positivity))
  have gr : 0 ≤ growth := by unfold growth; positivity
  have ra : 4*growth*240^23/5184 ≤ (4/5:ℝ)*13^56 := by norm_num [growth]
  have rb : 4*5^56*growth*240^5 ≤ (5/6:ℝ)*13^56 := by norm_num [growth]
  have hA' : 240^(23*t+e+1:ℕ) ≤ (240:ℝ)^(23*t+2:ℕ) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hB' : 240^d ≤ (240:ℝ)^(5*t+1:ℕ) := pow_le_pow_right₀ (by norm_num) (by dsimp [d]; omega)
  obtain ⟨ma,mb⟩ := size_margins ht
  change 4^t*F.re.natAbs ≤ _ ∧ 4^t*5^(56*t)*F.im.natAbs ≤ _
  constructor
  · suffices (4:ℝ)^t*(F.re.natAbs:ℝ) ≤ (13:ℝ)^(56*t) by exact_mod_cast this
    calc
      _ ≤ 4^t*(5*(23*(t:ℝ)+1)*growth^t*(240^(23*t+2)*(1/5184:ℝ)^t)) := by gcongr; exact hA.trans (by gcongr)
      _ = ((5*240^2)*(23*(t:ℝ)+1))*(4*growth*240^23/5184)^t := by
        rw [pow_add,pow_mul 240]; simp only [div_pow,mul_pow,one_pow]; ring
      _ ≤ ((5*240^2)*(23*(t:ℝ)+1))*((4/5)*13^56)^t := by gcongr
      _ = ((5*240^2)*(23*(t:ℝ)+1)*(4/5:ℝ)^t)*13^(56*t) := by rw [mul_pow,pow_mul 13]; ring
      _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right ma (by positivity : 0 ≤ (13:ℝ)^(56*t))
  · suffices (4:ℝ)^t*5^(56*t)*(F.im.natAbs:ℝ) ≤ (13:ℝ)^(56*t) by exact_mod_cast this
    calc
      _ ≤ 4^t*5^(56*t)*(5*(23*(t:ℝ)+1)*growth^t*240^(5*t+1)) := by gcongr; exact hB.trans (by gcongr)
      _ = ((5*240)*(23*(t:ℝ)+1))*(4*5^56*growth*240^5)^t := by
        rw [pow_succ,pow_mul 240,pow_mul 5]; simp only [mul_pow]; ring
      _ ≤ ((5*240)*(23*(t:ℝ)+1))*((5/6)*13^56)^t := by gcongr
      _ = ((5*240)*(23*(t:ℝ)+1)*(5/6:ℝ)^t)*13^(56*t) := by rw [mul_pow,pow_mul 13]; ring
      _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right mb (by positivity : 0 ≤ (13:ℝ)^(56*t))

/-- The two explicit rows satisfy the arithmetic hypotheses for every block. -/
theorem thirteen_pade_pairs (t : ℕ) (ht : 100 ≤ t) : TwoBand.A274721.ThirteenPadePair t := by
  let F := row seed13 (star seed13) (5*t) (9*t)
  let G := row seed13 (star seed13) (5*t+1) (9*t)
  have hz : (seed13:ℂ) ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    norm_num [GaussianInt.toComplex_def₂,seed13] at hh
  have hn : (seed13:ℂ) ≠ (star seed13:GaussianInt) := by
    intro h
    have hh := seed13_bounds.2.2
    rw [h,sub_self,norm_zero] at hh
    norm_num at hh
  refine ⟨F,G,gaussian_rows hz hn (5*t) (9*t), ?_⟩
  have spec (e : ℕ) (he : e ≤ 1) :
      let W := row seed13 (star seed13) (5*t+e) (9*t)
      seed13^(14*t) ∣ W ∧ 4^t*W.re.natAbs ≤ 13^(56*t) ∧
        4^t*5^(56*t)*W.im.natAbs ≤ 5*t*13^(56*t) := by
    obtain ⟨hA,hB⟩ := row_at_seed ht he
    refine ⟨(pow_dvd_pow seed13 (by omega : 14*t ≤ (5*t+e)+9*t+1)).trans (dvd_mul_right ..), hA, ?_⟩
    exact hB.trans (Nat.le_mul_of_pos_left _ (by omega))
  intro W hW
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hW
  rcases hW with rfl | rfl
  · exact spec 0 (by decide)
  · exact spec 1 (by decide)

end Pade

/-- All small roots at 13 are excluded unconditionally from exponent 5 onward. -/
theorem exclude_thirteen {n k : ℕ} (hn : 5 ≤ n) (hk : k < 5 ^ n) :
    ¬ 13 ^ n ∣ k ^ 2 + 1 := by
  by_cases hcap : n ≤ 5999
  · exact certified_13 n k hn hcap hk
  · exact exclude_thirteen_of_pade_pairs Pade.thirteen_pade_pairs (by omega) hk

/-! ## 4. Endgame at p = 17 for n ≥ 6000 and main conditional theorems -/

/-- Exact base comparison: `25 ^ 22 < 17 ^ 25`, i.e. `22 log 25 < 25 log 17`. -/
theorem size_ratio : (25 : ℕ) ^ 22 < 17 ^ 25 := by decide +kernel

/-- Elementary contradiction at `p = 17` for `n ≥ 6000` given the exponentiated
spectral height inequality (equation (5) of `A274721-direct-proof.pdf`). -/
theorem integer_endgame {n k : ℕ} (hn : 6000 ≤ n) (hk : k < 5 ^ n)
    (height : 17 ^ (1880 * n) ≤ (k ^ 2 + 1) ^ 1647 * 17 ^ 50000) : False := by
  have hm : k ^ 2 + 1 ≤ 25 ^ n := (square_lt (by omega) hk).le
  have h22 : (k ^ 2 + 1) ^ 22 ≤ 17 ^ (25 * n) := by
    apply (Nat.pow_le_pow_left hm 22).trans
    rw [pow_right_comm 25 n 22, pow_mul 17 25 n]
    exact Nat.pow_le_pow_left size_ratio.le n
  generalize he : 50000 = a at height
  generalize hb : 1647 = b at height
  have hu := Nat.pow_le_pow_left height 22
  rw [← pow_mul, mul_pow, pow_right_comm (k ^ 2 + 1) b 22, ← pow_mul 17 a 22] at hu
  have h := hu.trans (Nat.mul_le_mul_right (17 ^ (a * 22)) (Nat.pow_le_pow_left h22 b))
  rw [← pow_mul 17 (25 * n) b, ← pow_add] at h
  exact (Nat.pow_lt_pow_right (by decide : 1 < 17) (by rw [← hb]; omega)).not_ge h

/-- The single unformalized external hypothesis (pure integer form) needed to close
OEIS A274721 via `A274721-direct-proof.pdf`. -/
def SpectralHeightBound17 : Prop :=
  ∀ n k : ℕ, 6000 ≤ n → k < 5 ^ n → 17 ^ n ∣ k ^ 2 + 1 →
    17 ^ (1880 * n) ≤ (k ^ 2 + 1) ^ 1647 * 17 ^ 50000

/-- Conditional proof of OEIS A274721 assuming only `SpectralHeightBound17`. -/
theorem main_of_spectral_height_bound (h17 : SpectralHeightBound17) :
    ∀ n : ℕ, 1 < n → a n = A034939 n ∨ a n = 5 ^ n - A034939 n := by
  intro n hn
  by_cases hsmall : n < 6000
  · exact verified_to_5999 n hn hsmall
  · exact root_case n hn
      (fun k hk => exclude_thirteen (by omega) hk)
      (fun k hk hr => integer_endgame (by omega) hk (h17 n k (by omega) hk hr))

/-- Equivalent real-logarithm form of equation (5) in `A274721-direct-proof.pdf`:
`1880 T ≤ 1647 H + 100000`, with `T = ord₁₇(k² + 1) log 17` and `H = log(k² + 1)`. -/
def RealSpectralHeightBound17 : Prop :=
  ∀ n k : ℕ, 6000 ≤ n → k < 5 ^ n → 17 ^ n ∣ k ^ 2 + 1 →
    1880 * ((padicValNat 17 (k ^ 2 + 1) : ℝ) * Real.log 17) ≤
      1647 * Real.log ((k : ℝ) ^ 2 + 1) + 100000

private lemma exp_100000_le : Real.exp (100000 : ℝ) ≤ (17 : ℝ) ^ (50000 : ℕ) := by
  have h2 : Real.exp 1 ^ 2 ≤ (17 : ℝ) :=
    (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 2).trans (by norm_num)
  have h1 : Real.exp (100000 : ℝ) = (Real.exp 1 ^ 2) ^ (50000 : ℕ) := by
    rw [← pow_mul, ← Real.exp_nat_mul]
    congr 1
    push_cast
    norm_num
  rw [h1]
  exact pow_le_pow_left₀ (pow_nonneg (Real.exp_pos _).le 2) h2 50000

/-- Exponentiating `1880 n log 17 ≤ 1647 log(k² + 1) + 100000` via `e² < 17` yields
the integer inequality used in `integer_endgame`. -/
theorem integer_bound_of_real_bound {n k : ℕ}
    (h : 1880 * ((n : ℝ) * Real.log 17) ≤
      1647 * Real.log ((k : ℝ) ^ 2 + 1) + 100000) :
    17 ^ (1880 * n) ≤ (k ^ 2 + 1) ^ 1647 * 17 ^ 50000 := by
  have hpos17 : (0 : ℝ) < 17 := by norm_num
  have hposM : (0 : ℝ) < (k : ℝ) ^ 2 + 1 := by positivity
  have hexp := Real.exp_le_exp.mpr h
  have hlhs : Real.exp (1880 * ((n : ℝ) * Real.log 17)) = (17 : ℝ) ^ (1880 * n) := by
    rw [show 1880 * ((n : ℝ) * Real.log 17) = ((1880 * n : ℕ) : ℝ) * Real.log 17 by
          push_cast; ring,
        Real.exp_nat_mul, Real.exp_log hpos17]
  have hrhs : Real.exp (1647 * Real.log ((k : ℝ) ^ 2 + 1) + 100000) =
      ((k : ℝ) ^ 2 + 1) ^ (1647 : ℕ) * Real.exp 100000 := by
    rw [Real.exp_add,
        show (1647 : ℝ) * Real.log ((k : ℝ) ^ 2 + 1) =
          ((1647 : ℕ) : ℝ) * Real.log ((k : ℝ) ^ 2 + 1) by simp only [Nat.cast_ofNat],
        Real.exp_nat_mul, Real.exp_log hposM]
  rw [hlhs, hrhs] at hexp
  have hreal : ((17 ^ (1880 * n) : ℕ) : ℝ) ≤
      (((k ^ 2 + 1) ^ 1647 * 17 ^ 50000 : ℕ) : ℝ) := by
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    exact hexp.trans (mul_le_mul_of_nonneg_left exp_100000_le (pow_nonneg hposM.le 1647))
  exact Nat.cast_le.mp hreal

/-- The real-logarithm inequality implies `SpectralHeightBound17`, including when
`ord₁₇(k² + 1)` strictly exceeds `n`. -/
theorem spectral_height_bound_of_real (h17 : RealSpectralHeightBound17) :
    SpectralHeightBound17 := by
  intro n k hn hk hr
  have hp17 : Nat.Prime 17 := by decide
  have hm : n ≤ padicValNat 17 (k ^ 2 + 1) := by
    rw [← Nat.factorization_def (k ^ 2 + 1) hp17]
    exact (hp17.pow_dvd_iff_le_factorization (by positivity)).mp hr
  have hmR : (n : ℝ) ≤ (padicValNat 17 (k ^ 2 + 1) : ℝ) := Nat.cast_le.mpr hm
  have hlog17 : (0 : ℝ) ≤ Real.log 17 := Real.log_nonneg (by norm_num)
  have hmono : 1880 * ((n : ℝ) * Real.log 17) ≤
      1880 * ((padicValNat 17 (k ^ 2 + 1) : ℝ) * Real.log 17) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmR hlog17) (by norm_num)
  exact integer_bound_of_real_bound (hmono.trans (h17 n k hn hk hr))

/-- Conditional proof of OEIS A274721 directly from the real-logarithm spectral
height inequality `RealSpectralHeightBound17`. -/
theorem main_of_real_spectral_height_bound (h17 : RealSpectralHeightBound17) :
    ∀ n : ℕ, 1 < n → a n = A034939 n ∨ a n = 5 ^ n - A034939 n :=
  main_of_spectral_height_bound (spectral_height_bound_of_real h17)

/-- Direct real-logarithm contradiction at `p = 17` for `n ≥ 6000` from any linear
bound `α * (n * log 17) ≤ β * log (k² + 1) + C` whose slope clears `log 25 / log 17`
and whose additive constant clears the `n = 6000` margin. -/
theorem real_log_endgame {α β C : ℝ} {n k : ℕ}
    (hβ : 0 ≤ β)
    (hslope : β * Real.log 25 ≤ α * Real.log 17)
    (hmargin : C < 6000 * (α * Real.log 17 - β * Real.log 25))
    (hn : 6000 ≤ n) (hk : k < 5 ^ n)
    (hbound : α * ((n : ℝ) * Real.log 17) ≤ β * Real.log ((k : ℝ) ^ 2 + 1) + C) : False := by
  have hlt : ((k : ℝ) ^ 2 + 1) < (25 : ℝ) ^ n := by
    exact_mod_cast square_lt (by omega) hk
  have hlog : Real.log ((k : ℝ) ^ 2 + 1) ≤ (n : ℝ) * Real.log 25 := by
    calc Real.log ((k : ℝ) ^ 2 + 1)
        ≤ Real.log ((25 : ℝ) ^ n) := Real.log_le_log (by positivity) hlt.le
      _ = (n : ℝ) * Real.log 25 := Real.log_pow 25 n
  have hmul : β * Real.log ((k : ℝ) ^ 2 + 1) ≤ β * ((n : ℝ) * Real.log 25) :=
    mul_le_mul_of_nonneg_left hlog hβ
  have hnR : (6000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hdiff : 0 ≤ α * Real.log 17 - β * Real.log 25 := sub_nonneg.mpr hslope
  have hgap : C < (n : ℝ) * (α * Real.log 17 - β * Real.log 25) :=
    lt_of_lt_of_le hmargin (mul_le_mul_of_nonneg_right hnR hdiff)
  linarith

private lemma candidate17_aux {n k : ℕ} (hn : 1 ≤ n) (hr : 17 ^ n ∣ k ^ 2 + 1) :
    4 ≤ k ∧ ¬ 17 ∣ k := by
  have h17 : 17 ∣ k ^ 2 + 1 := (dvd_pow_self 17 (by omega)).trans hr
  have hndvd : ¬ 17 ∣ k := by
    intro h
    have hsq : 17 ∣ k ^ 2 := h.trans (dvd_pow_self k (by decide : 2 ≠ 0))
    exact (by decide : ¬ 17 ∣ 1) ((Nat.dvd_add_iff_right hsq).mpr h17)
  have h4 : 4 ≤ k := by
    by_contra! hlt
    interval_cases k <;> revert h17 <;> decide
  exact ⟨h4, hndvd⟩

/-- Flexible conditional proof of OEIS A274721 from any linear bound
`α * (n * log 17) ≤ β * log(k² + 1) + C` for `n ≥ 6000`, `4 ≤ k < 5 ^ n`,
`¬ 17 ∣ k`, `17 ^ n ∣ k ^ 2 + 1`. -/
theorem main_of_linear_log_bound_17 {α β C : ℝ}
    (hβ : 0 ≤ β)
    (hslope : β * Real.log 25 ≤ α * Real.log 17)
    (hmargin : C < 6000 * (α * Real.log 17 - β * Real.log 25))
    (hbound : ∀ n k : ℕ, 6000 ≤ n → 4 ≤ k → k < 5 ^ n → ¬ 17 ∣ k → 17 ^ n ∣ k ^ 2 + 1 →
      α * ((n : ℝ) * Real.log 17) ≤ β * Real.log ((k : ℝ) ^ 2 + 1) + C) :
    ∀ n : ℕ, 1 < n → a n = A034939 n ∨ a n = 5 ^ n - A034939 n := by
  intro n hn
  by_cases hsmall : n < 6000
  · exact verified_to_5999 n hn hsmall
  · refine root_case n hn (fun k hk => exclude_thirteen (by omega) hk) ?_
    intro k hk hr
    obtain ⟨h4, hndvd⟩ := candidate17_aux (by omega) hr
    exact real_log_endgame hβ hslope hmargin (by omega) hk (hbound n k (by omega) h4 hk hndvd hr)

/-- Flexible conditional proof of OEIS A274721 from any linear bound
`α * (ord₁₇(k² + 1) * log 17) ≤ β * log(k² + 1) + C` for `n ≥ 6000`, `4 ≤ k < 5 ^ n`,
`¬ 17 ∣ k`, `17 ^ n ∣ k ^ 2 + 1`. -/
theorem main_of_linear_padic_log_bound_17 {α β C : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hslope : β * Real.log 25 ≤ α * Real.log 17)
    (hmargin : C < 6000 * (α * Real.log 17 - β * Real.log 25))
    (hbound : ∀ n k : ℕ, 6000 ≤ n → 4 ≤ k → k < 5 ^ n → ¬ 17 ∣ k → 17 ^ n ∣ k ^ 2 + 1 →
      α * ((padicValNat 17 (k ^ 2 + 1) : ℝ) * Real.log 17) ≤
        β * Real.log ((k : ℝ) ^ 2 + 1) + C) :
    ∀ n : ℕ, 1 < n → a n = A034939 n ∨ a n = 5 ^ n - A034939 n := by
  refine main_of_linear_log_bound_17 hβ hslope hmargin ?_
  intro n k hn h4 hk hndvd hr
  have hp17 : Nat.Prime 17 := by decide
  have hm : n ≤ padicValNat 17 (k ^ 2 + 1) := by
    rw [← Nat.factorization_def (k ^ 2 + 1) hp17]
    exact (hp17.pow_dvd_iff_le_factorization (by positivity)).mp hr
  have hmR : (n : ℝ) ≤ (padicValNat 17 (k ^ 2 + 1) : ℝ) := Nat.cast_le.mpr hm
  have hlog17 : (0 : ℝ) ≤ Real.log 17 := Real.log_nonneg (by norm_num)
  have hmono : α * ((n : ℝ) * Real.log 17) ≤
      α * ((padicValNat 17 (k ^ 2 + 1) : ℝ) * Real.log 17) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmR hlog17) hα
  exact hmono.trans (hbound n k hn h4 hk hndvd hr)

end TwoBand.A274721
