-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Combinatorics.Graph.VertexDeletion.Classification

-- Trureturing at 5f1bb01d92f79c036c93b564d2a7931573620ef4.
theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro b hb
  obtain ⟨hTrees, hIntoNC, hSubcubic, hDegreeTwo⟩ := Ugurlu33528.result b hb
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ε hε
    obtain ⟨k, q, _, _, hTree⟩ := hTrees ε hε
    exact ⟨Ugurlu33528.UniformVertex b k q, inferInstance, inferInstance,
      Ugurlu33528.uniformHost b k q, inferInstance, hTree⟩
  · intro V _ _ G _ Δ hConnected hOrder hΔ hDegree hTarget
    exact hIntoNC G Δ hConnected hOrder hΔ hDegree hTarget
  · intro pc
    change (Ugurlu33528.subcubicTreeOptimisticOutOfNC b pc).Nonempty ∧
      sInf (Ugurlu33528.subcubicTreeOptimisticOutOfNC b pc) = 0
    refine ⟨?_, hSubcubic pc⟩
    obtain ⟨q, _, hTree, hDegree, hOrder, hPositive, _⟩ :=
      Ugurlu33528.subcubic_tree_out_of_nc_arbitrarily_small b hb 1 zero_lt_one
    let G := Ugurlu33528.uniformHost b 1 q
    let target := if pc then Ugurlu33528.pcDamage G else Ugurlu33528.lccDamage G
    have hTarget : 0 < Ugurlu33528.damageMaximum target b := by
      cases pc
      · exact hPositive.2.2
      · exact hPositive.2.1
    exact ⟨Ugurlu33528.optimisticDamageRatio (Ugurlu33528.ncDamage G) target b,
      Ugurlu33528.UniformVertex b 1 q, inferInstance, inferInstance, G, inferInstance,
      hTree, hDegree, hOrder, hTarget, rfl⟩
  · intro V _ _ G _ hConnected hDegree hOrder
    exact hDegreeTwo G hConnected hDegree hOrder
