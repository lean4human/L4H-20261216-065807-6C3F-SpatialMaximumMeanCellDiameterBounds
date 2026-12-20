import ArrangementIncidence
import Mathlib.Data.Finset.Powerset

namespace ArrangementIncidence

/-- Different vertices of a simple arrangement have different sets of
active hyperplanes. -/
noncomputable def vertexActiveEmbedding {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) (s : Fin n → Bool) :
    {p : E605 d // vertex605 (region605 a b s) p} ↪
      {T : Finset (Fin n) // T ∈ (Finset.univ.powersetCard d)} where
  toFun p := ⟨activePlanes a b p.1,Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _,((vertex_iff_card_activePlanes hSimple s p.1).mp p.2).2⟩⟩
  inj' := by
    rintro ⟨p,hp⟩ ⟨q,hq⟩ h
    have hActive : activePlanes a b p = activePlanes a b q := congrArg Subtype.val h
    have hCard := ((vertex_iff_card_activePlanes hSimple s p).mp hp).2
    obtain ⟨x,_,hUnique⟩ := hSimple.2.1 (activePlanes a b p) hCard
    apply Subtype.ext
    exact (hUnique p (fun i hi => (mem_activePlanes a b p i).mp hi)).trans
      (hUnique q (fun i hi => (mem_activePlanes a b q i).mp (hActive ▸ hi))).symm

noncomputable abbrev regionVerticesFintype {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) (s : Fin n → Bool) :
    Fintype {p : E605 d // vertex605 (region605 a b s) p} :=
  Fintype.ofInjective (vertexActiveEmbedding hSimple s) (vertexActiveEmbedding hSimple s).injective

theorem card_regionVertices_le_choose {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) (s : Fin n → Bool) :
    letI := regionVerticesFintype hSimple s
    Fintype.card {p : E605 d // vertex605 (region605 a b s) p} ≤ n.choose d := by
  let _ := regionVerticesFintype hSimple s
  have hCard := Fintype.card_le_of_injective _ (vertexActiveEmbedding hSimple s).injective
  simpa only [Fintype.card_coe,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin] using hCard

end ArrangementIncidence
