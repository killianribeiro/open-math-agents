import FormalConjectures.ErdosProblems.«827»

/-!
Prover 2 (direct-construction route), partial result.
The count hypothesis of the poor-case leaf reads
  23310 + 21·ΣDef' ≤ Σ_a Σ_{T ∋ a} (m_a(T) - 12),
where m_a(T) is the size of T's radius class at a, and 23310 = 37·630 is exactly the number of
flags (a, T) with a ∈ T. With fan_le (m_a(T) ≤ 36) every summand is at most 24, so at least
972 flags lie in a dense class (m ≥ 13). This lemma is the abstract counting step.
-/
namespace OMA.Prover2
open Finset

lemma dense_flags {ι : Type*} (s : Finset ι) (f : ι → ℕ) (hf : ∀ i ∈ s, f i ≤ 36)
    (h : 23310 ≤ ∑ i ∈ s, (f i - 12)) : 972 ≤ (s.filter (fun i => 13 ≤ f i)).card := by
  classical
  have split : ∑ i ∈ s, (f i - 12) = ∑ i ∈ s.filter (fun i => 13 ≤ f i), (f i - 12) := by
    rw [sum_filter]
    refine sum_congr rfl (fun i _ => ?_)
    split_ifs with hi
    · rfl
    · omega
  have bound : ∑ i ∈ s.filter (fun i => 13 ≤ f i), (f i - 12) ≤
      ∑ _i ∈ s.filter (fun i => 13 ≤ f i), 24 := by
    refine sum_le_sum (fun i hi => ?_)
    have := hf i (mem_filter.mp hi).1
    omega
  rw [sum_const, smul_eq_mul] at bound
  omega

/-- Combined with the leaf's count hypothesis: any nonnegative deficiency only strengthens it. -/
lemma dense_flags_of_count {ι : Type*} (s : Finset ι) (f : ι → ℕ) (D : ℕ)
    (hf : ∀ i ∈ s, f i ≤ 36) (h : 23310 + 21 * D ≤ ∑ i ∈ s, (f i - 12)) :
    23310 + 21 * D ≤ 24 * (s.filter (fun i => 13 ≤ f i)).card := by
  classical
  have split : ∑ i ∈ s, (f i - 12) = ∑ i ∈ s.filter (fun i => 13 ≤ f i), (f i - 12) := by
    rw [sum_filter]
    refine sum_congr rfl (fun i _ => ?_)
    split_ifs with hi
    · rfl
    · omega
  have bound : ∑ i ∈ s.filter (fun i => 13 ≤ f i), (f i - 12) ≤
      ∑ _i ∈ s.filter (fun i => 13 ≤ f i), 24 := by
    refine sum_le_sum (fun i hi => ?_)
    have := hf i (mem_filter.mp hi).1
    omega
  rw [sum_const, smul_eq_mul] at bound
  omega

end OMA.Prover2
