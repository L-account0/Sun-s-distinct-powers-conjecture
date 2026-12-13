import SunMiddle
import OMAReductions.R_arxiv_1811_10503_R2_H2_R1_H1_R1_H2_R1

example : OMA.R_arxiv_1811_10503_R2_H2_R1_H1_R1.H2 := @OMA.solution
#print axioms SunDistinctPowers.parity
#print axioms SunDistinctPowers.large_orders
#print axioms OMA.solution

namespace SunAudit
open OMA.R_arxiv_1811_10503_R2_H2_R1_H1_R1_H2_R1

theorem eight : H1 := by
  intro G _ _ gap A size block cls orders
  exact OMA.solution 8 (by decide) G gap A size block cls
    (fun x hx => ⟨(orders x hx).1, (orders x hx).2.1⟩)

theorem nine : H2 := by
  intro n hn
  exact OMA.solution n (by omega)

theorem via_children : OMA.R_arxiv_1811_10503_R2_H2_R1_H1_R1.H2 :=
  OMA.R_arxiv_1811_10503_R2_H2_R1_H1_R1_H2_R1.main eight nine

/-- The residual problem in the single-class branch only. -/
def SmallPrime : Prop := ∀ n : ℕ, 8 ≤ n → ∀ (G : Type) [CommGroup G] [Finite G],
  (∀ g : G, orderOf g ∉ Finset.Icc 2 (n + 1)) → ∀ A : Finset G, A.card = n →
  (∀ b ∈ A, ∃ a ∈ A, a ≠ b ∧ ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ b ^ n = a ^ k) →
  (∀ a ∈ A, ∀ b ∈ A, Subgroup.zpowers a = Subgroup.zpowers b) →
  (∀ a ∈ A, n + 3 ≤ orderOf a ∧ orderOf a < 2 * n ∧ (orderOf a).Prime) →
  ∃ a : Fin n → G, Function.Injective a ∧ Set.range a = (A : Set G) ∧
    Function.Injective (fun i : Fin n => a i ^ (i.val + 1))

/-- The common-order and least-factor arguments follow @ethduke's parent reduction. -/
theorem bottom_of_small_prime (small : SmallPrime) :
    OMA.R_arxiv_1811_10503_R2_H2_R1_H1_R1.H1 := by
  intro n hn G _ _ gap A size block cls orders
  by_cases large : ∀ a ∈ A, 2 * n ≤ orderOf a
  · refine SunDistinctPowers.large_orders (fun g hg => gap g ?_) A size large
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hg
    exact Finset.mem_Icc.mpr ⟨hl, by omega⟩
  push Not at large
  obtain ⟨b, hb, lt⟩ := large
  apply small n hn G gap A size block cls
  intro a ha
  have eq : orderOf a = orderOf b := by
    rw [← Nat.card_zpowers, ← Nat.card_zpowers, cls a ha b hb]
  obtain ⟨lo, hi⟩ := orders a ha
  refine ⟨lo, by omega, ?_⟩
  by_contra composite
  have sq := Nat.minFac_sq_le_self (by omega : 0 < orderOf a) composite
  have hp := Nat.minFac_prime (by omega : orderOf a ≠ 1)
  have hd := Nat.minFac_dvd (orderOf a)
  have hg := gap (a ^ (orderOf a / (orderOf a).minFac))
  rw [orderOf_pow_orderOf_div (by omega) hd, Finset.mem_Icc] at hg
  apply hg
  exact ⟨hp.two_le, by nlinarith⟩

theorem remaining :
    SmallPrime → OMA.R_arxiv_1811_10503_R2_H2_R1.H1 :=
  fun small => OMA.R_arxiv_1811_10503_R2_H2_R1_H1_R1.main
    (bottom_of_small_prime small) OMA.solution

#print axioms eight
#print axioms nine
#print axioms via_children
#print axioms remaining
end SunAudit
