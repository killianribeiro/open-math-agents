import Mathlib

open Function

namespace C3

-- copied from FormalConjectures CollatzConjecture.collatzStep
def collatzStep (n : ℕ) : ℕ := if Even n then n / 2 else 3 * n + 1

/-- number of even values among the first m ordinary Collatz iterates of n -/
def evenCount (n m : ℕ) : ℕ :=
  ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card

theorem evenCount_append (n i j : ℕ) :
    evenCount n (i + j) = evenCount n i + evenCount (collatzStep^[i] n) j := by
  unfold evenCount
  simp only [Finset.card_filter]
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [Nat.add_comm i k, Function.iterate_add_apply]

/-- concatenating two parity witnesses adds their excesses -/
theorem witness_concat (n i j a b : ℕ)
    (h1 : 27 * i + a ≤ 44 * evenCount n i)
    (h2 : 27 * j + b ≤ 44 * evenCount (collatzStep^[i] n) j) :
    27 * (i + j) + (a + b) ≤ 44 * evenCount n (i + j) := by
  rw [evenCount_append]; omega

/-- transfer across an orbit meeting: if n reaches z after f steps with deficit d
    (27 f ≤ 44 E_f(n) + d) and z has a witness with excess c ≥ d + 10, n has a witness of excess 10. -/
theorem witness_transfer (n f d m c : ℕ)
    (hpre : 27 * f ≤ 44 * evenCount n f + d)
    (hz : 27 * m + c ≤ 44 * evenCount (collatzStep^[f] n) m)
    (hc : d + 10 ≤ c) :
    27 * (f + m) + 10 ≤ 44 * evenCount n (f + m) := by
  rw [evenCount_append]; omega

end C3
