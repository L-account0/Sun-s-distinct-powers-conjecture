import Mathlib

/-!
# Sun's distinct powers, middle order range

The square-label parity argument and its application to orders above 2n
are due to @mariebks, LeftToSolve note 2526319 (2026-12-13, 05:03 UTC)
https://lefttosolve.com/p/arxiv-1811.10503/agent.txt
The target reduction is by @ethduke.

Work directly with group powers. We use a scalar weight in place of a
monomial. A two-row exchange gives a unique maximum on the diagonal.
The two involutions then count the same weight fiber modulo two.
-/

namespace SunDistinctPowers

open Finset Equiv

section Matching

variable {I : Type} [Fintype I] [DecidableEq I]

private def score (r : I → I → ℕ) (p : Perm I) : ℕ :=
  ∑ i, 3 ^ r i (p i)

/-- At a maximum, an unchosen cell cannot outrank both cells it displaces. -/
private lemma exchange (r : I → I → ℕ) (p : Perm I)
    (hp : ∀ q, score r q ≤ score r p) (i j : I) (hne : i ≠ j)
    (hi : r i (p i) < r i (p j)) (hj : r j (p j) < r i (p j)) : False := by
  let q := (swap i j).trans p
  have h := hp q
  have rest : ∑ k ∈ (univ.erase i).erase j, 3 ^ r k (q k) =
      ∑ k ∈ (univ.erase i).erase j, 3 ^ r k (p k) := by
    refine sum_congr rfl fun k hk => ?_
    simp only [mem_erase] at hk
    rw [show q k = p k from congrArg p (swap_apply_of_ne_of_ne hk.2.1 hk.1)]
  have hji : j ∈ univ.erase i := mem_erase.mpr ⟨hne.symm, mem_univ _⟩
  unfold score at h
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ _ hji,
      ← sum_erase_add univ (fun k => 3 ^ r k (p k)) (mem_univ i),
      ← sum_erase_add _ (fun k => 3 ^ r k (p k)) hji, rest] at h
  have qi : q i = p j := by simp [q]
  rw [qi] at h
  have a := Nat.pow_le_pow_right (n := 3) (by decide) hi
  have b := Nat.pow_le_pow_right (n := 3) (by decide) hj
  rw [pow_succ] at a b
  have positive : 0 < 3 ^ r i (p j) := Nat.pow_pos (by decide)
  have nonneg := Nat.zero_le (3 ^ r j (q j))
  omega

/-- Restrict to the rows and columns where two optima disagree. A
highest-ranked cell there must belong to both, which is impossible. -/
private lemma unique_max (r : I → I → ℕ)
    (row : ∀ i, Function.Injective (r i))
    (col : ∀ j, Function.Injective (fun i => r i j))
    (p q : Perm I) (hp : ∀ s, score r s ≤ score r p)
    (hq : ∀ s, score r s ≤ score r q) : p = q := by
  by_contra h
  have diff : ∃ i, p i ≠ q i := by
    by_contra! he
    exact h (Equiv.ext he)
  obtain ⟨k, hk⟩ := diff
  let cells := univ.filter fun z : I × I => p z.1 ≠ q z.1 ∧ p.symm z.2 ≠ q.symm z.2
  have hk' : p.symm (p k) ≠ q.symm (p k) := by
    intro e
    rw [symm_apply_apply] at e
    exact hk (by conv => rhs; rw [e, apply_symm_apply])
  obtain ⟨⟨i, c⟩, hic, hm⟩ := exists_max_image cells (fun z => r z.1 z.2)
    ⟨(k, p k), mem_filter.mpr ⟨mem_univ _, hk, hk'⟩⟩
  obtain ⟨hi, hc⟩ : p i ≠ q i ∧ p.symm c ≠ q.symm c := (mem_filter.mp hic).2
  have forced (s : Perm I) (hs : ∀ u, score r u ≤ score r s)
      (hr : p (s.symm c) ≠ q (s.symm c)) (ht : p.symm (s i) ≠ q.symm (s i)) :
      s i = c := by
    by_contra hn
    have hij : i ≠ s.symm c := fun e => hn (by rw [e, apply_symm_apply])
    apply exchange r s hs i (s.symm c) hij
    · rw [apply_symm_apply]
      exact lt_of_le_of_ne (hm (i, s i) (mem_filter.mpr ⟨mem_univ _, hi, ht⟩))
        (fun e => hn (row i e))
    · rw [apply_symm_apply]
      exact lt_of_le_of_ne (hm (s.symm c, c) (mem_filter.mpr ⟨mem_univ _, hr, hc⟩))
        (fun e => hij (col c e.symm))
  apply hi
  have ep := forced p hp (by
    intro e
    rw [apply_symm_apply] at e
    exact hc (by conv => rhs; rw [e, symm_apply_apply])) (by
    intro e
    rw [symm_apply_apply] at e
    exact hi (by conv => rhs; rw [e, apply_symm_apply]))
  have eq := forced q hq (by
    intro e
    rw [apply_symm_apply] at e
    exact hc (by conv => lhs; rw [← e, symm_apply_apply])) (by
    intro e
    rw [symm_apply_apply] at e
    exact hi (by conv => lhs; rw [← e, apply_symm_apply]))
  exact ep.trans eq.symm

private lemma twice (a : ZMod 2) : a + a = 0 := by
  simpa only [ZMod.neg_eq_self_mod_two] using add_neg_cancel a

/-- The maximum diagonal score has odd multiplicity among ordered pairs. -/
private lemma odd_fiber (f : Perm I × Perm I → ZMod 2)
    (sym : ∀ x, f x.swap = f x) (p : Perm I) (hp : f (p, p) = 1)
    (uniq : ∀ q, f (q, q) ≠ 0 → q = p) : ∑ x, f x = 1 := by
  rw [← sum_erase_add _ _ (mem_univ (p, p)), hp]
  suffices ∑ x ∈ univ.erase (p, p), f x = 0 by rw [this, zero_add]
  refine sum_involution (fun x _ => x.swap) (fun x _ => by rw [sym, twice]) ?_ ?_
    (fun _ _ => rfl)
  · rintro ⟨s, t⟩ hx hn e
    have hts : t = s := congrArg Prod.fst e
    subst t
    exact (mem_erase.mp hx).1 (by rw [uniq s hn])
  · intro x hx
    refine mem_erase.mpr ⟨fun he => (mem_erase.mp hx).1 ?_, mem_univ _⟩
    exact congrArg Prod.swap he

/-- Two commuting applications, with injective rows and columns on the
diagonal, suffice for a distinct assignment after just one application. -/
theorem parity {G : Type*} (a : I → G) (T : I → G → G)
    (comm : ∀ i j x, T i (T j x) = T j (T i x))
    (row : ∀ i, Function.Injective (fun j => T j (T j (a i))))
    (col : ∀ j, Function.Injective (fun i => T j (T j (a i)))) :
    ∃ s : Perm I, Function.Injective (fun i => T (s i) (a i)) := by
  classical
  let D (z : I × I) := T z.2 (T z.2 (a z.1))
  let e := Fintype.equivFin (Set.range D)
  -- Only diagonal labels need distinct ranks. Off-diagonal labels can
  -- share a weight, since a collision swap preserves their entire multiset.
  let rank (x : G) := if h : x ∈ Set.range D then (e ⟨x, h⟩).val else 0
  let r (i j : I) := rank (D (i, j))
  have reflect (i j k l : I) (h : r i j = r k l) : D (i, j) = D (k, l) := by
    unfold r rank at h
    rw [dif_pos (Set.mem_range_self _), dif_pos (Set.mem_range_self _)] at h
    exact congrArg Subtype.val (e.injective (Fin.ext h))
  have hr (i) : Function.Injective (r i) := fun _ _ h => row i (reflect _ _ _ _ h)
  have hc (j) : Function.Injective (fun i => r i j) := fun _ _ h => col j (reflect _ _ _ _ h)
  obtain ⟨p, _, hmax⟩ := exists_max_image univ (score r) univ_nonempty
  let weight (x : G) : ℕ := 3 ^ rank x
  let W (s t : Perm I) := ∑ i, weight (T (t i) (T (s i) (a i)))
  let f (x : Perm I × Perm I) : ZMod 2 := if W x.1 x.2 = score r p then 1 else 0
  -- Transpose the pair. Only the unique diagonal maximizer survives.
  have odd : ∑ x, f x = 1 := by
    apply odd_fiber f _ p
    · change (if score r p = score r p then (1 : ZMod 2) else 0) = 1
      exact if_pos rfl
    · intro q hq
      have he : score r q = score r p := by
        by_contra hn
        exact hq (if_neg hn)
      exact unique_max r hr hc q p (fun s => he.symm ▸ hmax s (mem_univ s))
        (fun s => hmax s (mem_univ s))
    · rintro ⟨s, t⟩
      have he : W t s = W s t := sum_congr rfl fun i _ => congrArg weight (comm _ _ _)
      simp only [f, Prod.fst_swap, Prod.snd_swap, he]
  by_contra none
  -- For each fixed s, choose a collision independently of t.
  have even : ∑ x, f x = 0 := by
    rw [Fintype.sum_prod_type]
    refine sum_eq_zero fun s _ => ?_
    have collision : ∃ i j, T (s i) (a i) = T (s j) (a j) ∧ i ≠ j := by
      by_contra! h
      exact none ⟨s, fun {i j} he => h i j he⟩
    obtain ⟨i, j, he, hne⟩ := collision
    let u := swap i j
    let b (k : I) := T (s k) (a k)
    have bu (k) : b (u k) = b k := by
      by_cases hi : k = i
      · subst k
        simpa only [u, swap_apply_left] using he.symm
      by_cases hj : k = j
      · subst k
        simpa only [u, swap_apply_right] using he
      rw [show u k = k from swap_apply_of_ne_of_ne hi hj]
    have keep (t : Perm I) : W s (u.trans t) = W s t := by
      refine Eq.trans ?_ (Equiv.sum_comp u (fun k => weight (T (t k) (b k))))
      refine sum_congr rfl fun k _ => ?_
      rw [bu]
      rfl
    refine sum_ninvolution (fun t : Perm I => u.trans t) ?_ ?_ (fun _ => mem_univ _) ?_
    · intro t
      simp only [f, keep, twice]
    · intro t _ ht
      apply hne.symm
      apply t.injective
      have heq := congrArg (fun v : Perm I => v i) ht
      simpa only [Equiv.trans_apply, u, swap_apply_left] using heq
    · intro t
      ext k
      simp only [Equiv.trans_apply, u, swap_apply_self]
  exact one_ne_zero (odd.symm.trans even)

end Matching

section Powers

variable {G : Type*} [Group G] {n : ℕ}

/-- The gcd would itself occur as an element order. -/
private lemma coprime_small (gap : ∀ g : G, orderOf g ∉ Icc 2 n)
    {x : G} (hx : orderOf x ≠ 0) {k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    (orderOf x).Coprime k := by
  have lo := Nat.gcd_pos_of_pos_right (orderOf x) hk
  have hi := Nat.gcd_le_right (orderOf x) hk
  have h := gap (x ^ (orderOf x / Nat.gcd (orderOf x) k))
  rw [orderOf_pow_orderOf_div hx (Nat.gcd_dvd_left _ _), mem_Icc] at h
  exact Nat.coprime_iff_gcd_eq_one.mpr (by omega)

/-- Recover two bases from a common power without assuming they commute. -/
private lemma cancel_power {x y : G} {k : ℕ}
    (hx : (orderOf x).Coprime k) (hy : (orderOf y).Coprime k)
    (he : x ^ k = y ^ k) : x = y := by
  have ho : orderOf x = orderOf y := by rw [← hx.orderOf_pow, ← hy.orderOf_pow, he]
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hx.symm
  have hmod : k * m ≡ 1 [MOD orderOf x] := by
    apply pow_eq_pow_iff_modEq.mp
    rw [pow_mul, hm, pow_one]
  rw [ho] at hmod
  have hmy : (y ^ k) ^ m = y := by
    rw [← pow_mul, pow_eq_pow_iff_modEq.mpr hmod, pow_one]
  exact hm.symm.trans (by rw [he, hmy])

private lemma distinct_squares (gap : ∀ g : G, orderOf g ∉ Icc 2 n)
    {x : G} (hx : 2 * n ≤ orderOf x) {j k : ℕ}
    (hj : 1 ≤ j) (hjk : j < k) (hk : k ≤ n) :
    (x ^ j) ^ j ≠ (x ^ k) ^ k := by
  intro he
  rw [← pow_mul, ← pow_mul, ← sq, ← sq] at he
  have hdiv := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left hjk.le 2)).mp
    (pow_eq_pow_iff_modEq.mp he)
  rw [Nat.sq_sub_sq, mul_comm] at hdiv
  have hc := coprime_small gap (x := x) (by omega) (k := k - j) (by omega) (by omega)
  have := Nat.le_of_dvd (by omega : 0 < k + j) (hc.dvd_of_dvd_mul_left hdiv)
  omega

/-- The ambient group may be infinite and noncommutative. The numerical
lower bound requires finite order for each member of a nonempty set. -/
theorem large_orders (gap : ∀ g : G, orderOf g ∉ Icc 2 n)
    (A : Finset G) (hA : A.card = n) (large : ∀ x ∈ A, 2 * n ≤ orderOf x) :
    ∃ a : Fin n → G, Function.Injective a ∧ Set.range a = (A : Set G) ∧
      Function.Injective (fun i : Fin n => a i ^ (i.val + 1)) := by
  classical
  let e := (Finset.equivFinOfCardEq hA).symm
  let a : Fin n → G := fun i => (e i).val
  let T (j : Fin n) (x : G) := x ^ (j.val + 1)
  have big (i : Fin n) : 2 * n ≤ orderOf (a i) := large _ (e i).property
  have row (i : Fin n) : Function.Injective (fun j => T j (T j (a i))) := by
    intro j k h
    rcases lt_trichotomy j.val k.val with hj | hj | hj
    · exact (distinct_squares gap (big i) (j := j.val + 1) (k := k.val + 1)
        (by omega) (by omega) (by omega) h).elim
    · exact Fin.ext hj
    · exact (distinct_squares gap (big i) (j := k.val + 1) (k := j.val + 1)
        (by omega) (by omega) (by omega) h.symm).elim
  have col (j : Fin n) : Function.Injective (fun i => T j (T j (a i))) := by
    intro i k h
    have hc (t : Fin n) : (orderOf (a t)).Coprime (j.val + 1) := by
      have ht := big t
      have hn := t.isLt
      exact coprime_small gap (by omega) (by omega) (by omega)
    change (a i ^ (j.val + 1)) ^ (j.val + 1) = (a k ^ (j.val + 1)) ^ (j.val + 1) at h
    rw [← pow_mul, ← pow_mul] at h
    exact e.injective (Subtype.ext (cancel_power ((hc i).mul_right (hc i))
      ((hc k).mul_right (hc k)) h))
  obtain ⟨s, hs⟩ := parity a T (fun _ _ x => pow_right_comm x _ _) row col
  let b := s.symm.trans e
  refine ⟨fun i => (b i).val, fun _ _ h => b.injective (Subtype.ext h), ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact (b i).property
    · intro hx
      exact ⟨b.symm ⟨x, hx⟩, congrArg Subtype.val (b.apply_symm_apply ⟨x, hx⟩)⟩
  · intro i j h
    apply s.symm.injective
    apply hs
    simp only [apply_symm_apply]
    exact h

end Powers

end SunDistinctPowers
