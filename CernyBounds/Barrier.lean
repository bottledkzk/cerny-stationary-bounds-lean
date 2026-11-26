import CernyBounds.Stationary

namespace CernyBounds.Benchmark

open CernyQE

/-- True rotates the 17 states. False sends 16 to 0 and fixes the other states. -/
def critical : Automaton (Fin 17) Bool where
  step q b := if b then q+1 else if q = 16 then 0 else q

private def state (i : ℕ) : Fin 17 := ⟨i % 17, Nat.mod_lt _ (by decide)⟩
private def prefixSet (k : ℕ) : Finset (Fin 17) := Finset.univ.filter (fun q => q.val < k)

def reset256 : List Bool := false :: (List.replicate 15 (List.replicate 16 true ++ [false])).flatten

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem reset256_correct : critical.IsReset reset256 ∧ reset256.length = 256 := by
  refine ⟨⟨0, ?_⟩, ?_⟩ <;> decide

/-- The two preimages of each interior state and the special final state determine all masses. -/
theorem stationary_shape (p : Bool → ℝ) (hp : IsLetterWeights p) (α : Fin 17 → ℝ)
    (hs : critical.IsStationary p α) :
    (∀ q : Fin 17, q ≠ 16 → α q = α 0) ∧ α 16 = p true * α 0 := by
  have preImages : ∀ i : Fin 15,
      critical.pre {state (i.val+1)} [false] = {state (i.val+1)} ∧
      critical.pre {state (i.val+1)} [true] = {state i.val} := by decide
  have avg (q : Fin 17) :
      p true * wt α (critical.pre {q} [true]) + p false * wt α (critical.pre {q} [false]) = α q := by
    simpa [Automaton.vecMul_M, Fintype.sum_bool, add_comm] using congrFun hs.2 q
  have total : p true + p false = 1 := by simpa [Fintype.sum_bool, add_comm] using hp.2
  have equal_step (i : Fin 15) : α (state (i.val+1)) = α (state i.val) := by
    have h := avg (state (i.val+1))
    rw [(preImages i).1, (preImages i).2] at h
    simp only [wt, Finset.sum_singleton] at h
    have mult : p true * (α (state (i.val+1)) - α (state i.val)) = 0 := by
      nlinarith [congrArg (fun t : ℝ => t * α (state (i.val+1))) total]
    exact sub_eq_zero.mp ((mul_eq_zero.mp mult).resolve_left (hp.1 true).ne')
  have first (i : ℕ) (hi : i ≤ 15) : α (state i) = α 0 := by
    induction i with
    | zero => rfl
    | succ i ih => exact (equal_step ⟨i,by omega⟩).trans (ih (by omega))
  have last := avg 16
  rw [show critical.pre {16} [true] = {state 15} by decide,
      show critical.pre {16} [false] = ∅ by decide] at last
  simp only [wt, Finset.sum_singleton, Finset.sum_empty, mul_zero, add_zero] at last
  refine ⟨?_, by simpa [first 15 le_rfl] using last.symm⟩
  intro q hq
  have back : state q.val = q := Fin.ext (Nat.mod_eq_of_lt q.isLt)
  have top : q.val ≤ 15 := by
    have hval : q.val ≠ 16 := fun e => hq (Fin.ext e)
    omega
  exact back ▸ first q.val top

private def alternatingMass (m s : ℝ) (i : ℕ) : ℝ :=
  ((i/2+1 : ℕ) : ℝ)*m + if i%2 = 0 then 0 else s

private theorem alternating_strict {m s : ℝ} (hs : 0 < s) (hm : s < m) :
    StrictMono (alternatingMass m s) := by
  apply strictMono_nat_of_lt_succ
  intro i
  by_cases even : i%2 = 0
  · simp only [alternatingMass, even, ite_true, show (i+1)%2 ≠ 0 by omega, ite_false,
      show (i+1)/2 = i/2 by omega]
    linarith
  · simp only [alternatingMass, even, ite_false, show (i+1)%2 = 0 by omega, ite_true,
      show (i+1)/2 = i/2+1 by omega]
    push_cast
    linarith

/-- Every positive stationary weighting has at least 31 eligible levels, whatever the target. -/
theorem at_least_31_levels (p : Bool → ℝ) (hp : IsLetterWeights p) (α : Fin 17 → ℝ)
    (positive : ∀ q, 0 < α q) (hs : critical.IsStationary p α) (q₀ : Fin 17) :
    31 ≤ (massLevels α q₀).card := by
  classical
  obtain ⟨uniform,last⟩ := stationary_shape p hp α hs
  have total : p true + p false = 1 := by simpa [Fintype.sum_bool, add_comm] using hp.2
  have pt : p true < 1 := by linarith [hp.1 false]
  have small : α 16 < α 0 := by
    rw [last]; simpa using (mul_lt_mul_of_pos_right pt (positive 0))
  have max0 : α q₀ ≤ α 0 := by
    by_cases e : q₀ = 16
    · simpa [e] using small.le
    · exact (uniform q₀ e).le
  have counts : ∀ k : Fin 17, (prefixSet k.val).card = k.val := by decide
  have ordinary (k : ℕ) (hk : k ≤ 16) : wt α (prefixSet k) = (k:ℝ)*α 0 := by
    unfold wt
    calc
      _ = ∑ _q ∈ prefixSet k, α 0 := by
        apply Finset.sum_congr rfl
        intro q hq
        have lt := (Finset.mem_filter.mp hq).2
        exact uniform q (fun e => by subst q; change 16 < k at lt; omega)
      _ = _ := by simp [counts ⟨k,by omega⟩]
  have excluded (k : ℕ) (hk : k ≤ 16) : (16 : Fin 17) ∉ prefixSet k := by
    intro h
    have lt : (16 : ℕ) < k := (Finset.mem_filter.mp h).2
    omega
  have shifted (k : ℕ) (hk : k ≤ 16) :
      wt α (insert 16 (prefixSet k)) = (k:ℝ)*α 0 + α 16 := by
    change (∑ q ∈ insert 16 (prefixSet k), α q) = _
    rw [Finset.sum_insert (excluded k hk)]
    change α 16 + wt α (prefixSet k) = _
    rw [ordinary k hk, add_comm]
  have full : wt α Finset.univ = 16*α 0 + α 16 := by
    rw [show (Finset.univ : Finset (Fin 17)) = insert 16 (prefixSet 16) by decide]
    simpa using shifted 16 le_rfl
  have member (i : ℕ) (hi : i < 31) : alternatingMass (α 0) (α 16) i ∈ massLevels α q₀ := by
    let k := i/2+1
    have kpos : 1 ≤ k := by dsimp [k]; omega
    have kle : k ≤ 16 := by dsimp [k]; omega
    have lower : α 0 ≤ (k:ℝ)*α 0 := by
      simpa using (mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ k by exact_mod_cast kpos) (positive 0).le)
    apply Finset.mem_filter.mpr
    by_cases even : i%2 = 0
    · simp only [alternatingMass, ite_eq_left even, add_zero]
      refine ⟨Finset.mem_image.mpr ⟨prefixSet k, Finset.mem_univ _, ordinary k kle⟩,
        max0.trans lower, ?_⟩
      rw [full]
      have cap := mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ 16 by exact_mod_cast kle) (positive 0).le
      change (k:ℝ)*α 0 < _
      linarith [positive 16]
    · simp only [alternatingMass, ite_eq_right even]
      refine ⟨Finset.mem_image.mpr ⟨insert 16 (prefixSet k), Finset.mem_univ _, shifted k kle⟩,
        ?_, ?_⟩
      · change α q₀ ≤ (k:ℝ)*α 0 + α 16
        linarith [positive 16]
      · have less : k < 16 := by dsimp [k]; omega
        rw [full]
        change (k:ℝ)*α 0 + α 16 < _
        have hreal : (k : ℝ) < 16 := by exact_mod_cast less
        linarith [mul_lt_mul_of_pos_right hreal (positive 0)]
  calc
    31 = (Finset.range 31).card := by simp
    _ ≤ _ := Finset.card_le_card_of_injOn (alternatingMass (α 0) (α 16))
      (fun i hi => member i (Finset.mem_range.mp hi)) (alternating_strict (positive 16) small).injective.injOn

/-- Even the best cost cut with the smallest possible level count is too large here. -/
theorem bound_barrier (p : Bool → ℝ) (hp : IsLetterWeights p) (α : Fin 17 → ℝ)
    (positive : ∀ q, 0 < α q) (hs : critical.IsStationary p α) (q₀ : Fin 17) (k : Fin 17) :
    424 ≤ (massLevels α q₀).card * (16 - k.val) + tierSum k.val := by
  have table : ∀ t : Fin 17, 424 ≤ 31 * (16-t.val) + tierSum t.val := by decide
  exact (table k).trans (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (at_least_31_levels p hp α positive hs q₀)) _)

/-- Counting all suffix preimages improves the best bound to 402, still above 256. -/
theorem suffix_barrier (p : Bool → ℝ) (hp : IsLetterWeights p) (α : Fin 17 → ℝ)
    (positive : ∀ q, 0 < α q) (hs : critical.IsStationary p α) (q₀ : Fin 17) (j : Fin 18)
    (hj : 2 ≤ j.val) :
    402 ≤ (massLevels α q₀).card * (17-j.val) + (2^j.val-2) := by
  have table : ∀ t : Fin 18, 2 ≤ t.val → 402 ≤ 31*(17-t.val) + (2^t.val-2) := by decide
  exact (table j hj).trans (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (at_least_31_levels p hp α positive hs q₀)) _)

end CernyBounds.Benchmark
