import ArrangementIncidence

namespace ArrangementIncidence

/-- A common kernel direction with one prescribed coordinate zero. -/
private theorem exists_common_kernel_direction_coord {d n : ℕ} (a : Forms605 d n)
    (T : Finset (Fin n)) (j : Fin d) (hCard : T.card + 1 < d) :
    ∃ v : E605 d, v ≠ 0 ∧ (∀ i ∈ T, a i v = 0) ∧ v j = 0 := by
  let f : E605 d →ₗ[ℝ] (Option T → ℝ) :=
    LinearMap.pi (fun i => i.elim (LinearMap.proj j) (fun t : T => a t))
  have hNoninj : ¬ Function.Injective f := by
    intro hInj
    have hRank := f.finrank_le_finrank_of_injective hInj
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
      Fintype.card_option, Fintype.card_coe] at hRank
    omega
  unfold Function.Injective at hNoninj
  push Not at hNoninj
  obtain ⟨v,w,heq,hne⟩ := hNoninj
  have hf : f (v-w) = 0 := by rw [map_sub,heq,sub_self]
  exact ⟨v-w,sub_ne_zero.mpr hne,fun i hi => congrFun hf (some ⟨i,hi⟩),congrFun hf none⟩

/-- If two distinct points share an exposed segment of a simple arrangement,
its relative interior lies on exactly one fewer planes than a vertex. -/
theorem edge_card_activePlanes_midpoint {d n : ℕ} {a : Forms605 d n}
    {b : Fin n → ℝ} {s : Fin n → Bool} (hSimple : simple605 a b)
    {x y : E605 d} (hx : x ∈ region605 a b s) (hy : y ∈ region605 a b s)
    (hEdge : edge605 (region605 a b s) x y) :
    (activePlanes a b ((1/2 : ℝ) • (x+y))).card + 1 = d := by
  obtain ⟨hNe,L,hEqual,hSupport,hSegment⟩ := hEdge
  let p : E605 d := (1/2 : ℝ) • (x+y)
  have hMid : p+p = x+y := by dsimp [p]; module
  have hp : p ∈ region605 a b s := by
    intro i
    have hx' := hx i
    have hy' := hy i
    change (if s i then a i x ≤ b i else b i ≤ a i x) at hx'
    change (if s i then a i y ≤ b i else b i ≤ a i y) at hy'
    change if s i then a i p ≤ b i else b i ≤ a i p
    have hMap := congrArg (a i) hMid
    simp only [map_add] at hMap
    cases hSign : s i <;> simp [hSign] at hx' hy' ⊢ <;> linarith
  let T := activePlanes a b p
  change T.card + 1 = d
  have ht : T.card < d := by
    have hLe : T.card ≤ d := card_activePlanes_le hSimple p
    by_contra! hGe
    have hCard : (activePlanes a b p).card = d := le_antisymm hLe hGe
    have hVertex := (vertex_iff_card_activePlanes hSimple s p).mpr ⟨hp,hCard⟩
    exact hNe (hVertex.2 x hx y hy hMid)
  by_contra hWrong
  have hLow : T.card + 1 < d := by omega
  obtain ⟨j,hj⟩ : ∃ j, x j ≠ y j := by
    by_contra! h
    exact hNe (funext h)
  obtain ⟨v,hv,hKernel,hCoord⟩ := exists_common_kernel_direction_coord a T j hLow
  obtain ⟨t,htPos,hPlus,hMinus⟩ := exists_two_steps_mem_region hp v
    (fun i hi => hKernel i ((mem_activePlanes a b p i).mpr hi))
  have hpPlus : L (p + t • v) = L x := by
    have hA := hSupport _ hPlus
    have hB := hSupport _ hMinus
    simp only [p,map_add,map_smul,smul_eq_mul,hEqual] at hA hB ⊢
    linarith
  obtain ⟨k,_,_,hk⟩ := hSegment _ hPlus hpPlus
  have hkCoord := congrFun hk j
  have hMidCoord := congrFun hMid j
  change p j + p j = x j + y j at hMidCoord
  change p j + t*v j = (1-k)*x j+k*y j at hkCoord
  have hFactor : (k-1/2)*(y j-x j) = 0 := by
    rw [hCoord,mul_zero,add_zero] at hkCoord
    linear_combination -hkCoord + hMidCoord / 2
  have hkEq : k = 1/2 := sub_eq_zero.mp
    ((mul_eq_zero.mp hFactor).resolve_right (sub_ne_zero.mpr hj.symm))
  have hAt : (1-k) • x + k • y = p := by
    rw [hkEq]
    dsimp [p]
    module
  rw [hAt] at hk
  apply hv
  exact (smul_eq_zero.mp (add_left_cancel (hk.trans (add_zero p).symm))).resolve_left htPos.ne'

private theorem nonneg_parameter {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    {s : Fin n → Bool} {x y z : E605 d} (hy : y ∈ region605 a b s)
    (hz : z ∈ region605 a b s) {i : Fin n}
    (hEq : a i x = b i) (hNe : a i y ≠ b i) {t : ℝ}
    (ht : z = (1-t) • x + t • y) : 0 ≤ t := by
  have hRegionY := hy i
  have hRegionZ := hz i
  have he := congrArg (a i) ht
  simp only [map_add,map_smul,smul_eq_mul,hEq] at he
  by_contra! htNeg
  cases hb : s i
  · change (if s i then a i y ≤ b i else b i ≤ a i y) at hRegionY
    change (if s i then a i z ≤ b i else b i ≤ a i z) at hRegionZ
    simp [hb] at hRegionY hRegionZ
    have hStrict : 0 < a i y - b i := sub_pos.mpr (lt_of_le_of_ne hRegionY hNe.symm)
    nlinarith [mul_neg_of_neg_of_pos htNeg hStrict]
  · change (if s i then a i y ≤ b i else b i ≤ a i y) at hRegionY
    change (if s i then a i z ≤ b i else b i ≤ a i z) at hRegionZ
    simp [hb] at hRegionY hRegionZ
    have hStrict : 0 < b i - a i y := sub_pos.mpr (lt_of_le_of_ne hRegionY hNe)
    nlinarith [mul_neg_of_neg_of_pos htNeg hStrict]

/-- Two vertices sharing a full set of supporting planes for an edge
are joined by the corresponding exposed segment. -/
theorem edge_of_card_common_activePlanes {d n : ℕ} {a : Forms605 d n}
    {b : Fin n → ℝ} {s : Fin n → Bool} (hSimple : simple605 a b)
    {x y : E605 d} (hx : vertex605 (region605 a b s) x)
    (hy : vertex605 (region605 a b s) y)
    (hCard : (activePlanes a b x ∩ activePlanes a b y).card + 1 = d) :
    edge605 (region605 a b s) x y := by
  let T := activePlanes a b x ∩ activePlanes a b y
  have hxCard := ((vertex_iff_card_activePlanes hSimple s x).mp hx).2
  have hyCard := ((vertex_iff_card_activePlanes hSimple s y).mp hy).2
  have hTx : T.card < (activePlanes a b x).card := by change T.card + 1 = d at hCard; omega
  have hTy : T.card < (activePlanes a b y).card := by change T.card + 1 = d at hCard; omega
  obtain ⟨i,hix,hiT⟩ := Finset.exists_mem_notMem_of_card_lt_card hTx
  obtain ⟨j,hjy,hjT⟩ := Finset.exists_mem_notMem_of_card_lt_card hTy
  have hiy : i ∉ activePlanes a b y := fun h => hiT (Finset.mem_inter.mpr ⟨hix,h⟩)
  have hjx : j ∉ activePlanes a b x := fun h => hjT (Finset.mem_inter.mpr ⟨h,hjy⟩)
  have hixEq := (mem_activePlanes a b x i).mp hix
  have hiyNe := fun h => hiy ((mem_activePlanes a b y i).mpr h)
  have hjyEq := (mem_activePlanes a b y j).mp hjy
  have hjxNe := fun h => hjx ((mem_activePlanes a b x j).mpr h)
  have hxNe : x ≠ y := fun he => hiyNe (he ▸ hixEq)
  let f (i : Fin n) := if s i then a i else -a i
  let L : E605 d →ₗ[ℝ] ℝ := ∑ i ∈ T, f i
  have hxT (k : Fin n) (hk : k ∈ T) : a k x = b k :=
    (mem_activePlanes a b x k).mp (Finset.mem_inter.mp hk).1
  have hyT (k : Fin n) (hk : k ∈ T) : a k y = b k :=
    (mem_activePlanes a b y k).mp (Finset.mem_inter.mp hk).2
  have hLe (z : E605 d) (hz : z ∈ region605 a b s) (k : Fin n) (hk : k ∈ T) :
      f k z ≤ f k x := by
    have hZ : if s k then a k z ≤ b k else b k ≤ a k z := hz k
    cases hSign : s k <;> simpa [f,hSign,hxT k hk] using hZ
  refine ⟨hxNe,L,?_,?_,?_⟩
  · simp only [L,LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro k hk
    cases hSign : s k <;> simp [f,hSign,hxT k hk,hyT k hk]
  · intro z hz
    simp only [L,LinearMap.sum_apply]
    exact Finset.sum_le_sum (fun k hk => hLe z hz k hk)
  · intro z hz hL
    have hzT (k : Fin n) (hk : k ∈ T) : a k z = b k := by
      have hTerm : f k z = f k x := by
        by_contra hNe
        have hLt := Finset.sum_lt_sum (fun k hk => hLe z hz k hk)
          ⟨k,hk,lt_of_le_of_ne (hLe z hz k hk) hNe⟩
        exact (ne_of_lt hLt) (by simpa only [L,LinearMap.sum_apply] using hL)
      cases hSign : s k <;> simpa [f,hSign,hxT k hk] using hTerm
    have hDen : a i y - a i x ≠ 0 := sub_ne_zero.mpr (by rwa [hixEq])
    let t : ℝ := (a i z - a i x) / (a i y - a i x)
    let w : E605 d := (1-t) • x + t • y
    have hWi : a i w = a i z := by
      change a i ((1-t) • x + t • y) = a i z
      simp only [map_add,map_smul,smul_eq_mul]
      have hMul : t * (a i y - a i x) = a i z - a i x :=
        div_mul_cancel₀ _ hDen
      linarith
    have hWT (k : Fin n) (hk : k ∈ T) : a k w = b k := by
      change a k ((1-t) • x + t • y) = b k
      simp only [map_add,map_smul,smul_eq_mul,hxT k hk,hyT k hk]
      ring
    let u := x + (z-w)
    have hInsert : (insert i T).card = d := by rw [Finset.card_insert_of_notMem hiT]; exact hCard
    obtain ⟨p,_,hUnique⟩ := hSimple.2.1 (insert i T) hInsert
    have hxInsert : ∀ k ∈ insert i T, a k x = b k := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact hixEq
      · exact hxT k hk
    have huInsert : ∀ k ∈ insert i T, a k u = b k := by
      intro k hk
      change a k (x+(z-w)) = b k
      rcases Finset.mem_insert.mp hk with rfl | hk
      · simp [map_add,map_sub,hWi,hixEq]
      · simp [map_add,map_sub,hxT k hk,hzT k hk,hWT k hk]
    have he : x + (z-w) = x := (hUnique u huInsert).trans (hUnique x hxInsert).symm
    have hzEq : z = w := sub_eq_zero.mp (add_left_cancel (he.trans (add_zero x).symm))
    have hSwap : z = (1-(1-t)) • y + (1-t) • x := by rw [hzEq]; dsimp [w]; module
    exact ⟨t,nonneg_parameter hy.1 hz hixEq hiyNe hzEq,
      by linarith [nonneg_parameter hx.1 hz hjyEq hjxNe hSwap],hzEq⟩

/-- Adjacent vertices in a region of a simple arrangement share exactly
one fewer active planes than the ambient dimension. -/
theorem edge_iff_card_common_activePlanes {d n : ℕ} {a : Forms605 d n}
    {b : Fin n → ℝ} {s : Fin n → Bool} (hSimple : simple605 a b)
    {x y : E605 d} (hx : vertex605 (region605 a b s) x)
    (hy : vertex605 (region605 a b s) y) :
    edge605 (region605 a b s) x y ↔
      (activePlanes a b x ∩ activePlanes a b y).card + 1 = d := by
  refine ⟨fun hEdge => ?_,edge_of_card_common_activePlanes hSimple hx hy⟩
  let p : E605 d := (1/2 : ℝ) • (x+y)
  have hMid : p+p = x+y := by dsimp [p]; module
  have hInter : activePlanes a b p = activePlanes a b x ∩ activePlanes a b y := by
    ext i
    simp only [Finset.mem_inter,mem_activePlanes]
    refine ⟨active_of_midpoint hx.1 hy.1 hMid,fun h => ?_⟩
    have hSum := congrArg (a i) hMid
    simp only [map_add,h.1,h.2] at hSum
    linarith
  rw [← hInter]
  exact edge_card_activePlanes_midpoint hSimple hx.1 hy.1 hEdge

end ArrangementIncidence
