import Target
import SpatialTargetComplete

theorem wishpool_solution : wishpool_target_prop :=
  ArrangementIncidence.spatial_target_of_unbounded_vertex_count
    (fun hn hSimple => ArrangementIncidence.unboundedVertexIncidence_threshold hSimple hn)
