import Mathlib

namespace CernyBounds

/-- Sum of the bounds 2, 6, 14, ... on the highest k cost levels. -/
def tierSum : ℕ → ℕ
  | 0 => 0
  | k + 1 => tierSum k + (2 ^ (k + 2) - 2)

theorem tierSum_closed (k : ℕ) : tierSum k + 2*k + 4 = 2^(k+2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have positive : 0 < 2^k := by positivity
    have big : 2 ≤ 2^(k+2) := by
      rw [pow_add]; norm_num; omega
    change tierSum k + (2^(k+2)-2) + 2*(k+1) + 4 = 2^(k+2+1)
    rw [show 2^(k+2+1) = 2^(k+2)*2 by exact pow_succ _ _]
    omega

/-- The extra unit of truncated cost is paid by precisely the steps above the cut. -/
private theorem peel (cost : ℕ → ℕ) (J h : ℕ) :
    (∑ i ∈ Finset.range J, min (cost i) (h+1)) =
      (∑ i ∈ Finset.range J, min (cost i) h) +
        ((Finset.range J).filter (fun i => h+1 ≤ cost i)).card := by
  have term (i : ℕ) : min (cost i) (h+1) =
      min (cost i) h + (if h+1 ≤ cost i then 1 else 0) := by split_ifs <;> omega
  simp_rw [term]
  rw [Finset.sum_add_distrib, Finset.card_filter]

/-- Abstract cost sum. The first k layers are counted with their own multiplicities. -/
theorem sum_cost_le (n J : ℕ) (cost : ℕ → ℕ)
    (bounded : ∀ i < J, cost i ≤ n-1)
    (tiers : ∀ t, t+2 ≤ n →
      ((Finset.range J).filter (fun i => n-(t+2)+1 ≤ cost i)).card ≤ 2^(t+2)-2)
    (k : ℕ) (hk : k+1 ≤ n) :
    (∑ i ∈ Finset.range J, cost i) ≤ J * (n-1-k) + tierSum k := by
  have layers (t : ℕ) (ht : t+1 ≤ n) :
      (∑ i ∈ Finset.range J, cost i) ≤
        (∑ i ∈ Finset.range J, min (cost i) (n-1-t)) + tierSum t := by
    induction t with
    | zero =>
      simp only [Nat.sub_zero, tierSum, Nat.add_zero]
      exact Finset.sum_le_sum (fun i hi => le_min le_rfl (bounded i (Finset.mem_range.mp hi)))
    | succ t ih =>
      have prev := ih (by omega)
      have cut : n-1-t = (n-(t+2))+1 := by omega
      rw [cut, peel] at prev
      have bound := tiers t (by omega)
      have cut' : n-1-(t+1) = n-(t+2) := by omega
      rw [cut', tierSum]
      omega
  have base : (∑ i ∈ Finset.range J, min (cost i) (n-1-k)) ≤ J*(n-1-k) := by
    calc
      _ ≤ ∑ _i ∈ Finset.range J, (n-1-k) := Finset.sum_le_sum (fun _ _ => min_le_right _ _)
      _ = _ := by simp
  exact (layers k hk).trans (Nat.add_le_add_right base _)

/-- A sufficient numerical condition when there are at most n-1+e steps. -/
theorem quadratic_arithmetic (n e : ℕ) (room : e+2 ≤ n)
    (threshold : 2^(e+3) ≤ n + e^2 + 3*e + 5) :
    (n-1+e) * (n-1-(e+1)) + tierSum (e+1) ≤ (n-1)^2 := by
  obtain ⟨s,rfl⟩ : ∃ s, n = s+e+2 := ⟨n-(e+2), by omega⟩
  have overhead := tierSum_closed (e+1)
  change tierSum (e+1) + 2*(e+1) + 4 = 2^(e+3) at overhead
  rw [show s+e+2-1 = s+e+1 by omega, show s+e+1-(e+1) = s by omega]
  nlinarith

end CernyBounds
