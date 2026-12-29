import Target

theorem wishpool_solution : wishpool_target_prop := by
  intro f h35 h55 h77
  have iterateShift (k : ℕ) (h : ∀ n, f (n + k) = f n + k) (n m : ℕ) :
      f (n + m * k) = f n + m * k := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.succ_mul, ← Nat.add_assoc, h, ih, Nat.add_assoc]
  have step (n : ℕ) : f (n + 1) = f n + 1 := by
    -- The two paths reach the same input since 1 + 5 * 35 + 55 = 3 * 77.
    suffices f (n + 1) + 230 = f n + 1 + 230 from Nat.add_right_cancel this
    calc
      f (n + 1) + 230 = f (n + 1 + 5 * 35) + 55 := by
        rw [iterateShift 35 h35 (n + 1) 5]
      _ = f (n + 1 + 5 * 35 + 55) := (h55 _).symm
      _ = f n + 1 + 230 := iterateShift 77 h77 n 3
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [step, ih, Nat.add_assoc]
