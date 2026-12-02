import OMAStatements.S_wp_first_order_theories

-- Problem: Shelah's main gap conjecture (uncountable theories, AECs, ℵ₁-saturated models)
-- Upstream: formal-conjectures statements/wp-first-order-theories.lean:0 (declaration OMA.S_wp_first_order_theories.main)
-- Credit: @h1neolzr7f (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.disproof : ¬ (type_of% @OMA.S_wp_first_order_theories.main) := by
  intro h
  have h1 := h.1 ⟨fun _ => ∅, fun _ => ∅⟩ ∅ 0
  exact not_le_of_gt h1.2.2.1 zero_le
