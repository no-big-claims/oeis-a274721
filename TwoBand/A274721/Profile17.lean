import TwoBand.A274721.SpectralBound17
import TwoBand.Height.CommonPartition
import TwoBand.Height.PresentationBounds

/-!
# Low-cost presentations for the two bands

We first choose one trace and then one simultaneous partition. Given a base field
description, adjoining an auxiliary odd prime gives a uniform cluster bound.
Use the same mark on all core intervals, with the upper reflection sign.
The last step converts any matching arithmetic realization into the transfer
needed for A274721. The construction of such a realization is still open here.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.A274721

open TwoBand.Height NumberField OAI.NumberTheory.Transcendence.Arith
open scoped BigOperators Classical

structure Partition17 where
  t : ℝ → ℕ
  step : IsNatStepProfile t
  small : |W_Q (fun u => (t u : ℝ))| < 1
  N : ℕ
  core : CorePartition N
  trace : Fin N → ℕ
  orders : Fin N → ℕ
  dom : ∀ i, orders i ≤ 2 * trace i
  trace_eq : SymPresentationResult.traceStep core trace = fun u => (t u : ℝ)
  mark_eq : SymPresentationResult.traceStep core orders = aProfile

theorem partition17_exists : Nonempty Partition17 := by
  obtain ⟨t, ht, hd, -, hw⟩ := exists_trace17
  obtain ⟨N, P, t', a, hdom, ht', ha⟩ := exists_common_nat_partition ht markOrders_step
    (by intro u; rw [markOrders_real]; exact hd u)
  exact ⟨⟨t, ht, hw, N, P, t', a, hdom, ht', ha.trans (funext markOrders_real)⟩⟩

namespace Partition17

variable (q : Partition17)

def archCost : ℝ := C_P_form q.core (fun i => (q.orders i : ℝ)) (fun _ => ()) +
    D_P_plus q.core (fun i => (q.orders i : ℝ))

/-- The constant label here records equality of marks at one embedding.
No two different embeddings are required to identify their marks. -/
structure Classes (F : CyclotomicFieldData) where
  Cls : Type
  [decEq : DecidableEq Cls]
  cls : F.G × Fin q.N → Cls
  valid : ValidClassPartition F (fun _ (_ : Unit) => ()) (fun s => (q.orders s.2 : ℝ))
    (fun _ => ()) cls
  exact_cost : A_star F q.core cls (fun s => (q.orders s.2 : ℝ))
    (fun s => (q.orders s.2 : ℝ)) = (Fintype.card F.G : ℝ) * q.archCost

attribute [instance] Classes.decEq

theorem classes_exist (F : CyclotomicFieldData) : Nonempty (q.Classes F) := by
  obtain ⟨Cls, dec, cls, hv, hc⟩ := lem_E_unmerged F q.core (fun _ (_ : Unit) => ())
    (fun i => (q.orders i : ℝ)) (fun _ => ())
  exact ⟨{ Cls := Cls, decEq := dec, cls := cls, valid := hv, exact_cost := hc }⟩

abbrev Packet {F : CyclotomicFieldData} (c : q.Classes F) (m J K : ℕ) :=
  SymPresentationResult F q.core q.trace q.orders q.orders c.cls m J K

/-- All sufficiently large degrees work for the profile calculation. The
constant Λ may depend on the class partition, but is fixed before the degree. -/
theorem low_cost (F₀ : BaseFieldData) (B : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (hp : M.Prime) (ho : M ≠ 2) (hu : M ∉ F₀.ramifiedPrimes),
    let F := F₀.adjoinCyclotomic M hp ho hu
    B ≤ M ∧ ∃ (c : q.Classes F) (J K : ℕ), 1 ≤ J ∧ 1 ≤ K ∧
    ∀ Λ : ℝ, 1 ≤ Λ → 2 ≤ Λ^2 → ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
      ∃ pres : q.Packet c m J K, pres.Λ = Λ ∧
        pres.cost ≤ ε * ((Fintype.card F.G : ℝ) * (dynkinIndex (2*m) : ℝ)) := by
  obtain ⟨J,M₀,hJ,hM⟩ := prop_E_presentation_cost q.core q.trace q.orders q.orders
    (fun _ => le_rfl) q.dom (2 * Fintype.card F₀.G) hε
  obtain ⟨M,hp,ho,hu,hb⟩ := exists_large_odd_prime_notMem F₀.ramifiedPrimes (max B M₀)
  let F := F₀.adjoinCyclotomic M hp ho hu
  obtain ⟨K,hK,hL⟩ := hM F (le_trans (le_max_right B M₀) hb)
    (fun z => (F₀.card_clusterSet_adjoinCyclotomic M hp ho hu z).le)
  obtain ⟨c⟩ := q.classes_exist F
  refine ⟨M,hp,ho,hu,(le_max_left B M₀).trans hb,c,J,K,hJ,hK,?_⟩
  intro Λ hΛ hΛ'
  obtain ⟨m₀,hm₀,hm⟩ := hL Λ hΛ hΛ'
  exact ⟨m₀,hm₀, fun m h => hm m h (fun _ (_ : Unit) => ()) (fun _ => ()) c.cls c.valid⟩


variable {q} {F : CyclotomicFieldData} {c : q.Classes F} {m J K : ℕ}

/-- An arithmetic realization includes the weighted volume comparison in
`SymTransferData.h_vol_comp` and the determinant bound in `Realizes.det`. -/
def Realized (k : ℕ) (pres : q.Packet c m J K) : Prop :=
  ∃ (V : Type) (_ : Fintype V)
    (D : SymTransferData (2*m) (Fintype.card F.G) V pres.ιP pres.ιH)
    (π : V → FinPlace (E0 k)), pres.Realizes D ∧ Matches17 k q.t D π

theorem error_obstruction {n k : ℕ} (hn : 6000 ≤ n) (hk : k < 5^n)
    (h17 : 17^n ∣ M_val k) (pres : q.Packet c m J K) (hr : Realized k pres) :
    (order17Log k / 500 - 21) * ((Fintype.card F.G : ℝ) * (dynkinIndex (2*m) : ℝ)) <
      pres.cost := by
  obtain ⟨V,inst,D,π,hr,hmatch⟩ := hr
  by_contra! h
  exact (hmatch.error_floor hn hk h17 q.small).not_ge (pres.normalized_error D hr h)

/-- The profile existence result alone cannot certify this candidate. Under
the counterexample hypotheses the entire displayed family lacks realizations. -/
theorem obstruction_family {n k : ℕ} (hn : 6000 ≤ n) (hk : k < 5^n)
    (h17 : 17^n ∣ M_val k) (q : Partition17) (F₀ : BaseFieldData) (B : ℕ) :
    ∃ (M : ℕ) (hp : M.Prime) (ho : M ≠ 2) (hu : M ∉ F₀.ramifiedPrimes),
    let F := F₀.adjoinCyclotomic M hp ho hu
    B ≤ M ∧ ∃ (c : q.Classes F) (J K : ℕ), 1 ≤ J ∧ 1 ≤ K ∧
    ∀ Λ : ℝ, 1 ≤ Λ → 2 ≤ Λ^2 → ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
      ∃ pres : q.Packet c m J K, pres.Λ = Λ ∧
        pres.cost ≤ 3 * ((Fintype.card F.G : ℝ) * (dynkinIndex (2*m) : ℝ)) ∧
        ¬ Realized k pres := by
  obtain ⟨M,hp,ho,hu,hB,c,J,K,hJ,hK,hL⟩ := q.low_cost F₀ B (ε := 3) (by norm_num)
  refine ⟨M,hp,ho,hu,hB,c,J,K,hJ,hK,?_⟩
  intro Λ hΛ hΛ'
  obtain ⟨m₀,hm₀,hm⟩ := hL Λ hΛ hΛ'
  refine ⟨m₀,hm₀,?_⟩
  intro m hm'
  obtain ⟨pres,hpres,hcost⟩ := hm m hm'
  refine ⟨pres,hpres,hcost,fun hr => ?_⟩
  exact (error_obstruction hn hk h17 pres hr).not_ge
    (hcost.trans (mul_le_mul_of_nonneg_right (budget_pos hn h17).le (by positivity)))


end Partition17
end TwoBand.A274721
