import TwoBand.A274721.FieldSetup
import TwoBand.Height.FiniteComparison
import TwoBand.Height.NullProfiles

/-!
Quantitative transfer for the two intervals in A274721.

A single finite symmetric power suffices if its normalized total error
is at most T/500 - 21. The result below gives a lower bound on that error
for any transfer at a putative counterexample. Constructing the transfer
with small enough error remains a separate mathematical obligation.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.A274721

open TwoBand.Height NumberField OAI.NumberTheory.Transcendence.Arith
open scoped BigOperators Classical

def order17Log (k : ℕ) : ℝ := padicValNat 17 (M_val k) * Real.log 17

def markMass : ℝ := intervalMass (2/5) (9/5) + intervalMass (4/5) (3/2)

/-- The two overlapping unit layers as a natural-valued profile. -/
def markOrders (u : ℝ) : ℕ :=
  (if u ∈ Set.Ico (2/5 : ℝ) (9/5) then 1 else 0) +
  (if u ∈ Set.Ico (4/5 : ℝ) (3/2) then 1 else 0)

lemma markOrders_real (u : ℝ) : (markOrders u : ℝ) = aProfile u := by
  simp [aProfile, markOrders, Set.indicator]

lemma markOrders_step : IsNatStepProfile markOrders := by
  refine ⟨[(2/5, 9/5, 1), (4/5, 3/2, 1)], ?_, ?_⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num
  · intro u
    simp [markOrders, Set.indicator]

/-- Supply the trace, with integral scalar offsets at every even degree. -/
theorem exists_trace17 :
    ∃ t : ℝ → ℕ, IsNatStepProfile t ∧
      (∀ u, aProfile u / 2 ≤ (t u : ℝ)) ∧
      (∀ (m : ℕ) (u : ℝ), 2*m*t u - m*markOrders u + m*markOrders u = 2*m*t u) ∧
      |W_Q (fun u => (t u : ℝ))| < 1 := by
  obtain ⟨t, ht, hdom, hW⟩ := cor_E3trace markOrders_step zero_lt_one
  refine ⟨t, ht, fun u => (markOrders_real u) ▸ hdom u, ?_, hW⟩
  intro m u
  have h : markOrders u ≤ 2 * t u := by
    exact_mod_cast (show (markOrders u : ℝ) ≤ 2 * (t u : ℝ) by linarith [hdom u])
  apply Nat.sub_add_cancel
  rw [mul_comm 2 m, mul_assoc]
  exact Nat.mul_le_mul_left m h

/-- The extra normalized error allowed below is at least three. -/
theorem budget_pos {n k : ℕ} (hn : 6000 ≤ n) (h17 : 17^n ∣ M_val k) :
    3 < order17Log k / 500 - 21 := by
  unfold order17Log
  linarith [T_gt_12000 hn h17]

/-- The entire mark may be charged to any single line without
exceeding half the flag mass. In particular this covers all possible
choices of which slots give a mark on that line. -/
theorem stable17 {n k : ℕ} (hn : 6000 ≤ n) (hk : k < 5^n) (h17 : 17^n ∣ M_val k)
    (z : Fin 2 → E0 k) (hz : z ≠ 0) :
    (∑ᶠ v : FinPlace (E0 k), if (placeFlag k v).cross z = 0 then v.place.weight *
      placeWeight k v else 0) + markMass <
      (∑ᶠ v : FinPlace (E0 k), v.place.weight * placeWeight k v) / 2 := by
  have hn1 : 1 ≤ n := by omega
  have h := half_mass_stability hn (one_le_k_of_dvd_17 hn1 h17) hk h17 z hz
  unfold markMass
  linarith [total_flag_mass_ge hn1 h17]

/-- Gap at the actual mark and its six flags. In unscaled units one
may lose T/500 - 10 beyond the mark height before the gap disappears. -/
theorem net_gap {n k : ℕ} (hn : 6000 ≤ n) (hk : k < 5^n) (h17 : 17^n ∣ M_val k) :
    markMass * hHex (markP k) + order17Log k / 500 - 10 <
      ∑ᶠ v : FinPlace (E0 k), v.place.weight * placeNet k v := by
  have hn1 : 1 ≤ n := by omega
  have hT := T_gt_12000 hn h17
  have hm := Real.log_nonneg (show (1 : ℝ) ≤ M_val k by exact_mod_cast M_val_pos k)
  have hlo := mul_le_mul_of_nonneg_right P_const_add_Q_const_gt.le
    (show (0 : ℝ) ≤ order17Log k by unfold order17Log; linarith)
  have hup := mul_le_mul_of_nonneg_right Q_const_add_R_div_3_lt.le hm
  have hmark := mul_le_mul_of_nonneg_left (hHex_markP_le (one_le_k_of_dvd_17 hn1 h17))
    (show 0 ≤ markMass by unfold markMass; rw [R_total_val]; norm_num)
  unfold markMass at hmark ⊢
  unfold order17Log at hlo ⊢
  linarith only [hlo, hup, hT, hmark, four_mul_sum_placeNet_ge hn1 h17,
    ratio_22H_lt_25T hn hk h17, cost_17_lt_eight, cost_small_primes_lt_eight, height_const_lt_24]

section Transfers

variable {d e : ℕ} {V P H : Type} [Fintype V] [Fintype P] [Fintype H]

/-- Comparison with the specific six flags after restriction to the base field.
Only fibres with nonzero net value require a local degree identity. -/
structure Matches17 (k : ℕ) (t : ℝ → ℕ) (D : SymTransferData d e V P H)
    (π : V → FinPlace (E0 k)) : Prop where
  positive : ∀ i, 0 ≤ D.n_v i
  degrees : ∀ v, placeNet k v ≠ 0 →
    (∑ i, if π i = v then D.n_v i else 0) = v.place.weight
  gain : ∀ i, placeW k (π i) ≤ D.G_v i
  weights : ∀ i, D.w_v i = placeWeight k (π i)
  heights : ∀ i, D.h_alpha i = hHex ((placeFlag k (π i)).alphaK (E0 k))
  trace : D.W_Q_t = W_Q (fun u => (t u : ℝ))
  mark : D.markHeightInt ≤ markMass * hHex (markP k)
  correction : D.C_P_val + D.D_P_val ≤ C_P_diag + D_P_max

variable {k : ℕ} {t : ℝ → ℕ} {D : SymTransferData d e V P H}
    {π : V → FinPlace (E0 k)}

/-- Use the general finite comparison with the specific two-band estimates. -/
lemma Matches17.compares (h : Matches17 k t D π) :
    Compares (fun v => v.place.weight) (placeNet k) (markMass * hHex (markP k))
      (C_P_diag + D_P_max) D π := by
  refine ⟨h.positive, h.degrees, ?_, h.mark, h.correction⟩
  intro i
  rw [h.weights, h.heights]
  exact sub_le_sub (h.gain i) le_rfl

lemma Matches17.net_le (h : Matches17 k t D π) :
    (∑ᶠ v : FinPlace (E0 k), v.place.weight * placeNet k v) ≤
      ∑ i, D.n_v i * (D.G_v i - D.w_v i * D.h_alpha i) := h.compares.net_le

/-- Any matching transfer at a potential exception must have large error.
This is strict even at the boundary of the error budget. -/
theorem Matches17.error_floor (h : Matches17 k t D π) {n : ℕ}
    (hn : 6000 ≤ n) (hk : k < 5^n) (h17 : 17^n ∣ M_val k)
    (ht : |W_Q (fun u => (t u : ℝ))| < 1) :
    order17Log k / 500 - 21 < D.totalErr / ((e : ℝ) * (dynkinIndex d : ℝ)) := by
  have ht' : |D.W_Q_t| ≤ 1 := h.trace.symm ▸ ht.le
  have hh := h.compares.finite_bound ht' (le_refl _)
  linarith only [hh, two_mul_CP_add_DP_lt_18, net_gap hn hk h17]

end Transfers

end TwoBand.A274721
