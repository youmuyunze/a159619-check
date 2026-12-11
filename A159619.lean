import OMAStatements.S_oeis_a159619

import Mathlib

/-!
# OEIS A159619: a(n) = A026491(n + 1) - 1

Both sequences are greedy least-element constructions through Thue-Morse; the defining sets are
translates of each other, so induction gives the relation.
-/

namespace A159619Corrected
open OMA.S_oeis_a159619


theorem p4_ones_bit (n : ℕ) : ones n = ones (n / 2) + n % 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp [ones]
  · unfold ones
    rw [Nat.digits_def' (by norm_num) h, List.count_cons]
    rcases Nat.mod_two_eq_zero_or_one n with g | g <;> simp [g]

theorem p4_o0 : ones 0 = 0 := by simp [ones]

theorem p4_o1 : ones 1 = 1 := by
  have h := p4_ones_bit 1
  have e : 1 / 2 = 0 := by norm_num
  rw [e, p4_o0] at h
  exact h

theorem p4_o2 : ones 2 = 1 := by
  have h := p4_ones_bit 2
  have e : 2 / 2 = 1 := by norm_num
  rw [e, p4_o1] at h
  exact h

theorem p4_o3 : ones 3 = 2 := by
  have h := p4_ones_bit 3
  have e : 3 / 2 = 1 := by norm_num
  rw [e, p4_o1] at h
  exact h

theorem p4_o4 : ones 4 = 1 := by
  have h := p4_ones_bit 4
  have e : 4 / 2 = 2 := by norm_num
  rw [e, p4_o2] at h
  exact h

theorem p4_ones_pow (k : ℕ) : ∀ j, j < 2 ^ k → ones (2 ^ k + j) = ones j + 1 := by
  induction k with
  | zero =>
    intro j hj
    have : j = 0 := by simpa using hj
    subst this
    rw [pow_zero, p4_o0]
    exact p4_o1
  | succ k ih =>
    intro j hj
    rw [pow_succ] at hj
    rw [p4_ones_bit (2 ^ (k + 1) + j), p4_ones_bit j]
    have e1 : (2 ^ (k + 1) + j) / 2 = 2 ^ k + j / 2 := by rw [pow_succ]; omega
    have e2 : (2 ^ (k + 1) + j) % 2 = j % 2 := by rw [pow_succ]; omega
    rw [e1, e2, ih (j / 2) (by omega)]
    ring

theorem p4_len (k : ℕ) : (thueBlock k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [thueBlock, List.length_append, List.length_map]
    rw [ih, pow_succ]
    ring

theorem p4_tm (k : ℕ) : ∀ i, i < 2 ^ k → (thueBlock k).getD i 0 = 1 + ones i % 2 := by
  induction k with
  | zero =>
    intro i hi
    have : i = 0 := by simpa using hi
    subst this
    simp [thueBlock, p4_o0]
  | succ k ih =>
    intro i hi
    rw [pow_succ] at hi
    simp only [thueBlock]
    by_cases h : i < 2 ^ k
    · rw [List.getD_append _ _ _ _ (by rw [p4_len]; exact h)]
      exact ih i h
    · obtain ⟨j, rfl⟩ : ∃ j, i = 2 ^ k + j := ⟨i - 2 ^ k, by omega⟩
      have hj : j < 2 ^ k := by omega
      rw [List.getD_append_right _ _ _ _ (by rw [p4_len]; omega), p4_len,
        Nat.add_sub_cancel_left]
      have h1 := ih j hj
      rw [List.getD_eq_getElem (hn := by rw [p4_len]; exact hj)] at h1
      rw [List.getD_eq_getElem (hn := by rw [List.length_map, p4_len]; exact hj),
        List.getElem_map, h1, p4_ones_pow k j hj]
      omega

theorem p4_tm1 (n : ℕ) : a001285 n = 1 + ones n % 2 :=
  p4_tm n n Nat.lt_two_pow_self

theorem p4_ex (N p : ℕ) (hp : p < 2) : ∃ m, N < m ∧ ones m % 2 = p := by
  have h1 := p4_ones_bit (2 * N + 2)
  have h2 := p4_ones_bit (2 * N + 3)
  have e1 : (2 * N + 2) / 2 = N + 1 := by omega
  have e2 : (2 * N + 3) / 2 = N + 1 := by omega
  have e3 : (2 * N + 2) % 2 = 0 := by omega
  have e4 : (2 * N + 3) % 2 = 1 := by omega
  rw [e1, e3] at h1
  rw [e2, e4] at h2
  by_cases h : ones (2 * N + 2) % 2 = p
  · exact ⟨2 * N + 2, by omega, h⟩
  · exact ⟨2 * N + 3, by omega, by omega⟩

theorem p4_shift (A B : Set ℕ) (hne : A.Nonempty)
    (h : ∀ k, k ∈ B ↔ (1 ≤ k ∧ k - 1 ∈ A)) : sInf B = sInf A + 1 := by
  have hA : sInf A ∈ A := Nat.sInf_mem hne
  have hm : sInf A + 1 ∈ B := (h _).2 ⟨by omega, by rw [Nat.add_sub_cancel]; exact hA⟩
  have hB : sInf B ∈ B := Nat.sInf_mem ⟨_, hm⟩
  have h1 : sInf B ≤ sInf A + 1 := Nat.sInf_le hm
  have h2 := (h _).1 hB
  have h3 : sInf A ≤ sInf B - 1 := Nat.sInf_le h2.2
  omega

theorem p4_b_succ (n : ℕ) :
    a026491 (n + 1) = sInf {k : ℕ | a026491 n < k ∧ a001285 (k - 1) = a001285 n} := by
  rw [a026491]

theorem p4_a_succ (n : ℕ) :
    a (n + 2) = sInf {m : ℕ | a (n + 1) < m ∧ ones m % 2 = ones (n + 2) % 2} := by
  rw [a]

theorem p4_b0 : a026491 0 = 1 := by
  rw [a026491]

theorem p4_a1 : a 1 = 4 := by
  rw [a]

theorem p4_b1 : a026491 1 = 4 := by
  have hmem : (4 : ℕ) ∈ {k : ℕ | a026491 0 < k ∧ a001285 (k - 1) = a001285 0} := by
    refine ⟨by rw [p4_b0]; norm_num, ?_⟩
    show a001285 3 = a001285 0
    rw [p4_tm1, p4_tm1, p4_o3, p4_o0]
  have hs := Nat.sInf_mem ⟨4, hmem⟩
  have hle := Nat.sInf_le hmem
  rw [← p4_b_succ 0] at hs hle
  obtain ⟨h1, h2⟩ := hs
  rw [p4_b0] at h1
  rw [p4_tm1, p4_tm1, p4_o0] at h2
  have h5 : a026491 (0 + 1) = 2 ∨ a026491 (0 + 1) = 3 ∨ a026491 (0 + 1) = 4 := by omega
  rcases h5 with g | g | g
  · rw [g] at h2
    have e : 2 - 1 = 1 := rfl
    rw [e, p4_o1] at h2
    omega
  · rw [g] at h2
    have e : 3 - 1 = 2 := rfl
    rw [e, p4_o2] at h2
    omega
  · exact g

theorem p4_b2 : a026491 2 = 5 := by
  have hmem : (5 : ℕ) ∈ {k : ℕ | a026491 1 < k ∧ a001285 (k - 1) = a001285 1} := by
    refine ⟨by rw [p4_b1]; norm_num, ?_⟩
    show a001285 4 = a001285 1
    rw [p4_tm1, p4_tm1, p4_o4, p4_o1]
  have hs := Nat.sInf_mem ⟨5, hmem⟩
  have hle := Nat.sInf_le hmem
  rw [← p4_b_succ 1] at hs hle
  obtain ⟨h1, _⟩ := hs
  rw [p4_b1] at h1
  have e : (2 : ℕ) = 1 + 1 := rfl
  rw [e]
  omega

theorem p4_key : ∀ n : ℕ, a026491 (n + 2) = a (n + 1) + 1 := by
  intro n
  induction n with
  | zero =>
    rw [p4_a1]
    exact p4_b2
  | succ n ih =>
    have e : n + 1 + 2 = (n + 2) + 1 := by ring
    rw [e, p4_b_succ (n + 2), p4_a_succ n, ih]
    apply p4_shift
    · obtain ⟨m, hm⟩ := p4_ex (a (n + 1)) (ones (n + 2) % 2) (Nat.mod_lt _ (by norm_num))
      exact ⟨m, hm⟩
    · intro k
      change (_ < k ∧ _ = _) ↔ (1 ≤ k ∧ (_ < k - 1 ∧ _ = _))
      simp only [p4_tm1]
      omega

end A159619Corrected

open OMA.S_oeis_a159619 A159619Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a159619.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e : 1 + (m + 1) = m + 2 := by ring
  rw [e, p4_key m]
  push_cast
  ring

