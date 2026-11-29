import CernyBounds.TwoWeights

namespace CernyBounds

open CernyQE

variable {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S]

omit [Fintype S] in
/-- A suffix of a shortest weight-changing word realizes every smaller positive cost
at the same mass. The prefix left to read is itself shortest for the suffix preimage. -/
theorem same_mass_at_cost (A : Automaton Q S) (α : Q → ℝ) (K : Finset Q) (c r : ℕ)
    (cost : A.cost α K = c) (hr : 0 < r) (hrc : r ≤ c) :
    ∃ T : Finset Q, wt α T = wt α K ∧ A.cost α T = r := by
  obtain ⟨⟨w,change_w,length_w⟩,short⟩ := minLen_eq_coe cost
  let v := w.drop r
  let T := A.pre K v
  have length_v : v.length = c-r := by simp [v,length_w]
  have same : wt α T = wt α K := not_ne_iff.mp (short v (by omega))
  have prefix_changes : wt α (A.pre T (w.take r)) ≠ wt α T := by
    rw [same]
    change wt α (A.pre (A.pre K (w.drop r)) (w.take r)) ≠ wt α K
    simpa only [← A.pre_append, List.take_append_drop] using change_w
  refine ⟨T, same, le_antisymm ?_ ?_⟩
  · have upper : A.cost α T ≤ (w.take r).length := minLen_le_length prefix_changes
    simpa [List.length_take, length_w, Nat.min_eq_left hrc] using upper
  · apply le_minLen_iff.mpr
    intro u changed
    have length_needed : r ≤ u.length := by
      by_contra! hu
      have same_u := not_ne_iff.mp (short (u++v) (by simp only [List.length_append]; omega))
      change wt α (A.pre T u) ≠ wt α T at changed
      rw [A.pre_append] at same_u
      exact changed (same_u.trans same.symm)
    exact_mod_cast length_needed

/-- Excess over the cut n-j along one extension process, before choosing a budget
for the part of each cost below the cut. -/
theorem process_suffix_excess (A : Automaton Q S) (sync : A.Synchronizing)
    (p : S → ℝ) (hp : IsLetterWeights p) (α : Q → ℝ) (positive : ∀ q, 0 < α q)
    (stationary : A.IsStationary p α) (q₀ : Q) (j : ℕ) (hj : 2 ≤ j) (hjn : j ≤ Fintype.card Q)
    (K : ℕ → Finset Q) (w : ℕ → List S) (J : ℕ) (start : K 0 = {q₀})
    (process : A.IsProcess α K w J) :
    (∑ i ∈ Finset.range J, ((w i).length - (Fintype.card Q - j))) ≤ 2^j - 2 := by
  classical
  let h := Fintype.card Q - j
  let pool := Finset.univ.filter (fun T : Finset Q =>
    T.Nonempty ∧ T ≠ Finset.univ ∧ ((h+1 : ℕ) : ℕ∞) ≤ A.cost α T)
  have pool_bound : pool.card ≤ 2^j-2 := lem_2_4_proved A sync
    (lem_2_1_proved A sync p hp α stationary positive) α positive j hj hjn
  obtain ⟨rising, _⟩ := sec54_process_props_proved A α positive K w J process
    (by simp [start])
  obtain ⟨members, _⟩ := stage_levels α q₀ K J start process.2 rising
  let c := fun i => (w i).length
  let bucket := fun i => pool.filter (fun T => wt α T = wt α (K i))
  have per (i : ℕ) (hi : i < J) : c i - h ≤ (bucket i).card := by
    obtain ⟨_,lo,top⟩ := Finset.mem_filter.mp (members i hi)
    rw [← Finset.card_range (c i - h)]
    apply Finset.card_le_card_of_surjOn (fun T => (A.cost α T).toNat - (h+1))
    intro r hr
    have range_r := Finset.mem_range.mp hr
    obtain ⟨T, equal_mass, equal_cost⟩ := same_mass_at_cost A α (K i) (c i) (h+1+r)
      (process.1 i hi).2.2.1.symm (by omega) (by omega)
    have nonempty : T.Nonempty := by
      by_contra! empty
      rw [empty] at equal_mass
      simp only [wt, Finset.sum_empty] at equal_mass
      have pos := positive q₀
      change α q₀ ≤ wt α (K i) at lo
      change 0 = wt α (K i) at equal_mass
      linarith
    have proper : T ≠ Finset.univ := fun full => top.ne (equal_mass.symm.trans (congrArg (wt α) full))
    have high : ((h+1 : ℕ) : ℕ∞) ≤ A.cost α T := by
      rw [equal_cost]
      exact_mod_cast (show h+1 ≤ h+1+r by omega)
    refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,nonempty,proper,high⟩,equal_mass⟩, ?_⟩
    simp only [equal_cost, ENat.toNat_natCast]
    omega
  have disjoint : ((Finset.range J : Finset ℕ) : Set ℕ).PairwiseDisjoint bucket := by
    intro i hi l hl unequal
    apply Finset.disjoint_left.mpr
    intro T in_i in_l
    have same := (Finset.mem_filter.mp in_i).2.symm.trans (Finset.mem_filter.mp in_l).2
    rcases lt_or_gt_of_ne unequal with order | order
    · exact (rising i l order (Finset.mem_range.mp hl).le).ne same
    · exact (rising l i order (Finset.mem_range.mp hi).le).ne same.symm
  have inside : (Finset.range J).biUnion bucket ⊆ pool := by
    intro T mem
    obtain ⟨i,_,in_i⟩ := Finset.mem_biUnion.mp mem
    exact (Finset.mem_filter.mp in_i).1
  calc
    _ ≤ ∑ i ∈ Finset.range J, (bucket i).card :=
      Finset.sum_le_sum (fun i hi => per i (Finset.mem_range.mp hi))
    _ = ((Finset.range J).biUnion bucket).card := (Finset.card_biUnion disjoint).symm
    _ ≤ pool.card := Finset.card_le_card inside
    _ ≤ _ := pool_bound

/-- Charge at most n-j for each visited mass and bound the remaining cost by
the number of distinct high-cost suffix preimages. -/
theorem rt_le_suffix_tiers (A : Automaton Q S) (sync : A.Synchronizing)
    (p : S → ℝ) (hp : IsLetterWeights p) (α : Q → ℝ) (positive : ∀ q, 0 < α q)
    (stationary : A.IsStationary p α) (q₀ : Q) (j : ℕ) (hj : 2 ≤ j) (hjn : j ≤ Fintype.card Q) :
    A.rt ≤ (((massLevels α q₀).card * (Fintype.card Q-j) + (2^j-2) : ℕ) : ℕ∞) := by
  classical
  let h := Fintype.card Q - j
  obtain ⟨K, w, J, start, process⟩ := sec54_process_exists_proved A sync p hp α stationary
    positive {q₀} (Finset.singleton_nonempty _)
  obtain ⟨rising, _, _, _, reset, _⟩ := sec54_process_props_proved A α positive K w J process
    (by simp [start])
  obtain ⟨_, stages⟩ := stage_levels α q₀ K J start process.2 rising
  let c := fun i => (w i).length
  have extras := process_suffix_excess A sync p hp α positive stationary q₀ j hj hjn K w J start process
  apply (reset ⟨q₀,start⟩).trans
  apply Nat.cast_le.mpr
  calc
    _ ≤ ∑ i ∈ Finset.range J, (h + (c i-h)) :=
      Finset.sum_le_sum (fun i _ => by change c i ≤ _; omega)
    _ = J*h + ∑ i ∈ Finset.range J, (c i-h) := by simp [Finset.sum_add_distrib]
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_right h stages) extras

/-- For fixed excess e, the suffix bound is quadratic once 2^(e+2) ≤ n+e²+e+1. -/
theorem reset_of_suffix_excess (A : Automaton Q S) (sync : A.Synchronizing)
    (p : S → ℝ) (hp : IsLetterWeights p) (u : Q → ℕ) (positive : ∀ q, 0 < u q)
    (stationary : A.IsStationary p (fun q => (u q : ℝ))) (q₀ : Q) (e : ℕ)
    (mass : (∑ q, u q) - u q₀ ≤ Fintype.card Q-1+e) (room : e+2 ≤ Fintype.card Q)
    (threshold : 2^(e+2) ≤ Fintype.card Q + e^2 + e + 1) :
    ∃ w, A.IsReset w ∧ w.length ≤ (Fintype.card Q-1)^2 := by
  have positive' (q : Q) : (0:ℝ) < u q := by exact_mod_cast positive q
  have plan := rt_le_suffix_tiers A sync p hp _ positive' stationary q₀ (e+2) (by omega) room
  apply minLen_le_iff.mp
  apply plan.trans
  apply Nat.cast_le.mpr
  apply (Nat.add_le_add_right (Nat.mul_le_mul_right _ ((card_massLevels_nat u q₀).trans mass)) _).trans
  generalize Fintype.card Q = n at *
  obtain ⟨s, rfl⟩ : ∃ s, n = s+e+2 := ⟨n-(e+2), by omega⟩
  have pow2 : 2 ≤ 2^(e+2) := by
    have pos : 0 < 2^e := by positivity
    rw [pow_add]; norm_num; omega
  have overhead := Nat.sub_add_cancel pow2
  rw [show s+e+2-1 = s+e+1 by omega, show s+e+2-(e+2) = s by omega]
  nlinarith

/-- Remaining integer mass at most n+1 suffices for every n ≥ 9. -/
theorem reset_of_suffix_excess_two (A : Automaton Q S) (sync : A.Synchronizing)
    (p : S → ℝ) (hp : IsLetterWeights p) (u : Q → ℕ) (positive : ∀ q, 0 < u q)
    (stationary : A.IsStationary p (fun q => (u q : ℝ))) (q₀ : Q)
    (hn : 9 ≤ Fintype.card Q) (mass : (∑ q, u q) - u q₀ ≤ Fintype.card Q+1) :
    ∃ w, A.IsReset w ∧ w.length ≤ (Fintype.card Q-1)^2 := by
  apply reset_of_suffix_excess A sync p hp u positive stationary q₀ 2
  · omega
  · omega
  · norm_num
    omega

theorem reset_of_three_doubled_nine (A : Automaton Q S) (sync : A.Synchronizing)
    (p : S → ℝ) (hp : IsLetterWeights p) (H : Finset Q) (three : H.card = 3)
    (stationary : A.IsStationary p (fun q => (doubled H q : ℝ))) (hn : 9 ≤ Fintype.card Q) :
    ∃ w, A.IsReset w ∧ w.length ≤ (Fintype.card Q-1)^2 := by
  obtain ⟨q₀,hq₀⟩ := Finset.card_pos.mp (show 0 < H.card by omega)
  apply reset_of_suffix_excess_two A sync p hp (doubled H) (fun q => by simp [doubled])
    stationary q₀ hn
  rw [sum_doubled, three]
  simp only [doubled, ite_eq_left hq₀]
  omega

end CernyBounds
