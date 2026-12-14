import Mathlib

def wishpool_target_prop : Prop := (
∀ f : Nat → Nat, (∀ n : Nat, f (n + 35) = f n + 35) → (∀ n : Nat, f (n + 55) = f n + 55) → (∀ n : Nat, f (n + 77) = f n + 77) → ∀ n : Nat, f n = f 0 + n
)
