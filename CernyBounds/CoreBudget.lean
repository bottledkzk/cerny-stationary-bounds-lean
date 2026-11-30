import Mathlib

namespace CernyBounds

/-- Half the worst translation overhead for a cycle with c outside states.
The last cap matters when the cycle has exactly half the states. -/
def coreTiers (r c : ℕ) : ℕ :=
  ∑ j ∈ Finset.range c, min (r - 2) (2*j + 1)

/-- Distinct checkpoint sizes outside the interval cut out by a connected
set of r-e states, excluding singleton and full checkpoints. -/
theorem outside_size_count (steps : Finset ℕ) (size : ℕ → ℕ) (r e : ℕ)
    (he : 1 ≤ e) (er : e ≤ r) (distinct : Set.InjOn size steps)
    (sizes : ∀ i ∈ steps, 2 ≤ size i ∧ size i < r ∧ (size i ≤ e ∨ r-e ≤ size i)) :
    steps.card ≤ min (r-2) (2*e-1) := by
  have allSizes : steps.image size ⊆ Finset.Ico 2 r := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_Ico.mpr ⟨(sizes i hi).1, (sizes i hi).2.1⟩
  have ends : steps.image size ⊆ Finset.Icc 2 e ∪ Finset.Ico (r-e) r := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨low, high, left | right⟩ := sizes i hi
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨low, left⟩)
    · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨right, high⟩)
  rw [← Finset.card_image_of_injOn distinct]
  apply le_min
  · simpa using Finset.card_le_card allSizes
  · have bound := (Finset.card_le_card ends).trans (Finset.card_union_le _ _)
    simp at bound
    omega

/-- Summing the tail multiplicities along a single sequence of expanding sets. -/
theorem core_delay_sum (steps : Finset ℕ) (depth : ℕ → ℕ) (r c : ℕ)
    (bounded : ∀ i ∈ steps, depth i ≤ c)
    (layers : ∀ j < c, (steps.filter (fun i => j < depth i)).card ≤
      min (r-2) (2*(c-1-j)+1)) :
    (∑ i ∈ steps, depth i) ≤ coreTiers r c := by
  classical
  have term (i : ℕ) (hi : i ∈ steps) :
      depth i = ∑ j ∈ Finset.range c, (if j < depth i then 1 else 0) := by
    have eq : (Finset.range c).filter (fun j => j < depth i) = Finset.range (depth i) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      have := bounded i hi
      omega
    rw [← Finset.card_filter, eq, Finset.card_range]
  calc
    _ = ∑ i ∈ steps, ∑ j ∈ Finset.range c, (if j < depth i then 1 else 0) :=
      Finset.sum_congr rfl term
    _ = ∑ j ∈ Finset.range c, (steps.filter (fun i => j < depth i)).card := by
      rw [Finset.sum_comm]
      simp_rw [Finset.card_filter]
    _ ≤ ∑ j ∈ Finset.range c, min (r-2) (2*(c-1-j)+1) :=
      Finset.sum_le_sum fun j hj => layers j (Finset.mem_range.mp hj)
    _ = coreTiers r c := Finset.sum_range_reflect (fun j => min (r-2) (2*j+1)) c

theorem coreTiers_le_square (r c : ℕ) : coreTiers r c ≤ c^2 := by
  induction c with
  | zero => simp [coreTiers]
  | succ c ih =>
    rw [coreTiers, Finset.sum_range_succ]
    change coreTiers r c + min (r-2) (2*c+1) ≤ _
    have h := min_le_right (r-2) (2*c+1)
    nlinarith

/-- Including the two equal halves, the translated words fit in the original
quadratic budget. Here r = ell+c = n-1. -/
theorem half_cycle_budget (ell c : ℕ) (hEll : 2 ≤ ell) (hc : 1 ≤ c) (half : c ≤ ell) :
    3 + (ell+c-2)*(ell+1) + 2*coreTiers (ell+c) c ≤ (ell+c)^2 := by
  by_cases eq : c = ell
  · subst ell
    obtain ⟨k, rfl⟩ : ∃ k, c = k+1 := ⟨c-1, by omega⟩
    rw [coreTiers, Finset.sum_range_succ]
    change 3 + _ + 2*(coreTiers (k+1+(k+1)) k + min _ _) ≤ _
    have prev := coreTiers_le_square (k+1+(k+1)) k
    have rate : k+1+(k+1)-2 = 2*k := by omega
    rw [rate, Nat.min_eq_left (by omega)]
    nlinarith
  · obtain ⟨j, rfl⟩ : ∃ j, ell = c+1+j := ⟨ell-(c+1), by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, c = k+1 := ⟨c-1, by omega⟩
    have prev := coreTiers_le_square (k+1+1+j+(k+1)) (k+1)
    rw [show k+1+1+j+(k+1)-2 = 2*k+j+1 by omega]
    nlinarith [Nat.zero_le (k*j)]

/-- With two new vertices per round, the entire extra cost telescopes. -/
theorem two_vertex_sum (outside : ℕ → ℕ) (k : ℕ)
    (growth : ∀ j < k, 0 < outside j ∧ outside (j+1) ≤ outside j - 2) :
    (∑ j ∈ Finset.range k, 2*(2*outside j-1)) + outside k*(outside k+1)
      ≤ outside 0*(outside 0+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have prev := ih (fun j hj => growth j (by omega))
    obtain ⟨pos, falls⟩ := growth k (by omega)
    have step : 2*(2*outside k-1) + outside (k+1)*(outside (k+1)+1)
        ≤ outside k*(outside k+1) := by
      by_cases one : outside k = 1
      · have next : outside (k+1) = 0 := by omega
        simp [one, next]
      · obtain ⟨t, ht⟩ : ∃ t, outside k = t+2 := ⟨outside k-2, by omega⟩
        have le : outside (k+1) ≤ t := by omega
        have prod := Nat.mul_le_mul le (Nat.add_le_add_right le 1)
        rw [ht, show 2*(t+2)-1 = 2*t+3 by omega]
        nlinarith
    rw [Finset.sum_range_succ]
    omega

theorem two_vertex_budget (ell c : ℕ) (hEll : 2 ≤ ell) :
    3 + (ell+c-2)*(ell+1) + c*(c+1) ≤ (ell+c)^2 := by
  obtain ⟨j, rfl⟩ : ∃ j, ell = j+2 := ⟨ell-2, by omega⟩
  rw [show j+2+c-2 = j+c by omega]
  nlinarith [Nat.zero_le (j*c)]

end CernyBounds
