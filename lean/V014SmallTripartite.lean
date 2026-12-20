import V014SmallLoad
import V014Tripartite

namespace MinusOne.Tripartite
open V014 V014.Torus6 V015

theorem positive_nonuniform_counterexample_small :
    ∃ μ : MinusOne.Tripartite.Edge 24 24 36 → Int, (∀ e, 0 < μ e) ∧
      (∃ e f, μ e ≠ μ f) ∧ ¬ SingleDefectConnected μ := by
  refine ⟨multiplicity (endpoint true), ?_, ?_, ?_⟩
  · have pos := endpoint_positive true
    intro e
    cases e with
    | ij i j => exact pos.2.2 i j
    | ik i k => exact pos.2.1 i k
    | jk j k => exact pos.1 j k
  · -- All 36 layers contain the diagonal (0,0). Auxiliary layer 12
    -- contains every column in row 0, giving a different multiplicity, 24.
    refine ⟨.ij 0 0, .ik 0 12, ?_⟩
    have diagonal : multiplicity (endpoint true) (.ij 0 0) = 36 := by decide +kernel
    have row : multiplicity (endpoint true) (.ik 0 12) = 24 := by decide +kernel
    omega
  · intro connected
    have same : multiplicity (endpoint false) = multiplicity (endpoint true) := by
      funext e
      cases e with
      | ij i j => exact (endpoint_sameMargins.2.2 i j).symm
      | ik i k => exact (endpoint_sameMargins.2.1 i k).symm
      | jk j k => exact (endpoint_sameMargins.1 j k).symm
    obtain ⟨ms, finish, peak⟩ := connected _ _ (endpoint_nonnegative true)
      (endpoint_nonnegative false) rfl same
    have reach := replay_of_peak_le_one peak
    rw [finish] at reach
    obtain ⟨t, ht, lo, hi⟩ := crossing_of_replay reach
    have lower := torus_boundary_lower _ lo hi
    have upper := boundary_at_prefix residual_load ms t
    have small := peak t ht
    omega

/-- Positive, nonuniform edge multiplicities do not guarantee single-defect
connectivity for all complete tripartite graphs with nonempty parts. -/
theorem not_always_singleDefectConnected_small :
    ¬ (∀ (I J K : Nat), 0 < I → 0 < J → 0 < K → ∀ μ : MinusOne.Tripartite.Edge I J K → Int,
      (∀ e, 0 < μ e) → (∃ e f, μ e ≠ μ f) → SingleDefectConnected μ) := by
  intro all
  obtain ⟨μ, pos, nonuniform, disconnected⟩ := positive_nonuniform_counterexample_small
  exact disconnected (all 24 24 36 (by decide) (by decide) (by decide) μ pos nonuniform)

#print axioms positive_nonuniform_counterexample_small
#print axioms not_always_singleDefectConnected_small

end MinusOne.Tripartite
