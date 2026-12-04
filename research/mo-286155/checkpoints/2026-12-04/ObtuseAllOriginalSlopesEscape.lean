import ObtuseFarLeftBandEscape

namespace OMA.S_mo_286155.ObtuseAllOriginalSlopesEscape

open TrapezoidBase ObtuseWedgePhase MirrorInteriorLeg MirrorTipConventions
open ReflectingCornerAims ObtuseApexEscapeFan ObtuseHorizontalProbe ReflectingCornerEscapeFan
open ObtuseIntermediateProbeEscape ObtuseLowerCornerAngularInterval ObtuseFarLeftBandEscape
open ReflectingPolynomialCertificate
open SourceBox (Parameter mix rayAt)

private def band : ProbeBox :=
  ⟨⟨123/40,61/40⟩,286/175,17/10,1144/1167,1,1/25,0,none,{}⟩

private def ranges (i : Fin 4) : ContactRange :=
  let h := band.height
  match i.val with
  | 0 => ⟨.tilt (-(3/5)),⟨none,none⟩,some (.const 0,h.scale (13/20))⟩
  | 1 => ⟨.tilt (17/10),⟨some (.const 0),none⟩,some (.const (31/200),h.scale (4/5))⟩
  | 2 => ⟨.flat (.const 1),⟨some (.const (1/25)),some (.const (17/10))⟩,
      some (.const (3/10),.const (band.ratioLower*band.sourceLower))⟩
  | _ => ⟨.flat h,⟨none,none⟩,some (h.scale (-(1/5)),h.scale (5/4))⟩

-- The right far corner after unfolding fourteen successive reflections.
private def tx : Linear := (band.height.scale (-(6761909/562105))).add (.const (389070/112421))
private def ty : Linear := (band.height.scale (-(348955/224842))).add (.const (19650/112421))

private def terminal (r : SourceBox.BoxRay) : Bool :=
  SourceBox.upperRightArrival (-(3/5)) (17/10) 1 band.height r ||
    (SourceBox.rightCornerArrivalWithRates (-(3/5)) (17/10) band.height r &&
      SourceBox.missesHorizontal (.const 1) (ranges 2).possible r)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked : SourceBox.checkTo ranges terminal 14 (band.launch tx ty)=true := by
  decide +kernel

private theorem launches_moving : SourceBox.moves (band.launch tx ty)=true := by
  decide +kernel

private theorem geometry_fits {ms : Fin 4 → Mirror} {K u : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (heightEq : band.height.at u=K)
    (apex : (0,0)∈(ms 0).closedSegment)
    (leftTop : (13/20:ℝ)*K≤max (ms 0).startPoint.2 (ms 0).endPoint.2)
    (rightLo : 0≤min (ms 1).startPoint.2 (ms 1).endPoint.2)
    (rightCover : min (ms 1).startPoint.2 (ms 1).endPoint.2≤31/200)
    (rightTop : (4/5:ℝ)*K≤max (ms 1).startPoint.2 (ms 1).endPoint.2)
    (nearLo : (1/25:ℝ)≤min (ms 2).startPoint.1 (ms 2).endPoint.1)
    (nearStart : min (ms 2).startPoint.1 (ms 2).endPoint.1≤3/10)
    (nearEnd : (band.ratioLower:ℝ)*(band.sourceLower:ℝ)≤max (ms 2).startPoint.1 (ms 2).endPoint.1)
    (nearHi : max (ms 2).startPoint.1 (ms 2).endPoint.1≤17/10)
    (farLeft : min (ms 3).startPoint.1 (ms 3).endPoint.1≤(-(1/5):ℝ)*K)
    (farRight : (5/4:ℝ)*K≤max (ms 3).startPoint.1 (ms 3).endPoint.1) :
    ∀ i, (ranges i).Fits u (ms i) := by
  have three : (3 : Fin 4).val=3 := rfl
  intro i
  apply range_fits_of_endpoint_bounds
  · rcases index_values i with rfl | rfl | rfl | rfl
    · simpa [ranges,Support.fits,Rat.cast_neg,Rat.cast_div] using geo.left
    · simpa [ranges,Support.fits,Rat.cast_div] using geo.right
    · simpa [ranges,Support.fits,Linear.const,Linear.at] using geo.near
    · simpa [ranges,Support.fits,three,heightEq] using geo.far
  · rcases index_values i with rfl | rfl | rfl | rfl
    all_goals simp [ranges,Bounds.holds,Support.coordReal,Linear.const,Linear.at,Rat.cast_div]
    · simpa using And.intro rightLo (rightLo.trans min_le_max)
    · simpa [one_div] using And.intro
        (And.intro nearLo (min_le_max.trans nearHi))
        (And.intro (nearLo.trans min_le_max) nearHi)
  · intro lo hi eq
    rcases index_values i with rfl | rfl | rfl | rfl
    all_goals obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq.symm)
    all_goals
      simp only [ranges,three,Support.coordReal]
    · refine ⟨by simpa using (height_range apex).1,?_⟩
      simpa [heightEq,Rat.cast_div] using leftTop
    · refine ⟨?_,?_⟩
      · simpa [Rat.cast_div] using rightCover
      · simpa [heightEq,Rat.cast_div] using rightTop
    · simpa [Rat.cast_div,Rat.cast_mul] using And.intro nearStart nearEnd
    · exact ⟨by simpa [heightEq,Rat.cast_div,Rat.cast_neg] using farLeft,
        by simpa [heightEq,Rat.cast_div] using farRight⟩

private theorem certificate_escape {ms : Fin 4 → Mirror} {K x y : ℝ}
    (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (heightLo : (123/40:ℝ)<K) (heightHi : K≤23/5) (yPos : 0<y)
    (yLo : (1144/1167:ℝ)≤y) (yHi : y≤1)
    (rLo : (286/175:ℝ)≤x/y) (rHi : x/y≤17/10)
    (fit : ∀ u, band.height.at u=K → ∀ i, (ranges i).Fits u (ms i))
    (nearRight : ∀ z∈(ms 2).closedSegment, z.1≤(17/10:ℝ)) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  let u := (K-(123/40:ℝ))/(61/40)
  have uPos : 0<u := div_pos (sub_pos.mpr heightLo) (by norm_num)
  have uLe : u≤1 := (div_le_one (by norm_num)).mpr (by linarith only [heightHi])
  have hEq : band.height.at u=K := by
    have eq : u*(61/40:ℝ)=K-123/40 := div_mul_cancel₀ _ (by norm_num)
    norm_num [band,Linear.at,Rat.cast_div]
    linarith only [eq]
  obtain ⟨a,aMem,ax⟩ := mix_parameter (by norm_num) rLo rHi
  obtain ⟨c,cMem,cy⟩ := mix_parameter (by norm_num) yLo yHi
  let p : Parameter := ⟨u,a,c,uPos,uLe,aMem,cMem⟩
  have xEq : (rayAt p (band.launch tx ty)).origin=(x,y) := by
    rw [launch_origin]
    change (mix a (band.ratioLower:ℝ) (band.ratioUpper:ℝ)*
      mix c (band.sourceLower:ℝ) (band.sourceUpper:ℝ),
      mix c (band.sourceLower:ℝ) (band.sourceUpper:ℝ))=_
    norm_num [band,Rat.cast_div]
    simp [ax,cy,div_mul_cancel₀ _ yPos.ne']
  have terminal_sound (r : SourceBox.BoxRay) (good : SourceBox.valid p r)
      (arrival : terminal r=true) : EscapesWithReflectingTips ms (rayAt p r) := by
    rcases (Bool.or_eq_true _ _).mp arrival with high | clear
    · obtain ⟨high,left,up,outward,t,tPos,corner⟩ := SourceBox.upper_right_arrival_sound p good high
      have cornerEq : advance (rayAt p r).origin (rayAt p r).direction t=((17/10)*K,K) := by
        change advance (rayAt p r).origin (rayAt p r).direction t=
          (((17/10:ℚ):ℝ)*band.height.at u,band.height.at u) at corner
        simpa [hEq,Rat.cast_div] using corner
      exact upper_right_corner_arrival_escapes geo (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by simpa using high) (by simpa [Rat.cast_neg,Rat.cast_div] using left) up
        (by simpa [Rat.cast_div] using outward) tPos cornerEq
    · obtain ⟨aim,miss⟩ := (Bool.and_eq_true _ _).mp clear
      have side : TrapezoidBase.side (ms 1) ((17/10:ℚ):ℝ) 0 := by
        simpa [Rat.cast_div] using geo.right
      obtain ⟨left,up,farRate,tiltUp,tiltLeft,t,tPos,corner⟩ :=
        SourceBox.right_corner_arrival_with_rates_sound p side good aim
      have cornerEq : advance (rayAt p r).origin (rayAt p r).direction t=((17/10)*K,K) := by
        change advance (rayAt p r).origin (rayAt p r).direction t=
          (((17/10:ℚ):ℝ)*band.height.at u,band.height.at u) at corner
        simpa [hEq,Rat.cast_div] using corner
      refine right_corner_arrival_escapes_of_departure_rates geo (by norm_num) (by norm_num)
        (by norm_num) (by simpa using nearRight) ?_
        (by simpa [Rat.cast_div] using left) up (by simpa [Rat.cast_div] using farRate)
        tiltUp (by simpa [Rat.cast_div] using tiltLeft) tPos cornerEq
      intro t
      have f := fit u hEq 2
      exact SourceBox.misses_horizontal_sound p
        ⟨f.line,f.limits,by simp⟩ good up miss
  have actual := SourceBox.checkTo_sound p Function.surjective_id (fit u hEq) terminal_sound
    (launch_valid p band tx ty) checked
  refine ⟨(rayAt p (band.launch tx ty)).direction,SourceBox.moves_at p launches_moving,?_⟩
  rw [←xEq]
  cases eq : rayAt p (band.launch tx ty)
  simpa [eq] using actual

/-- With the original two tilted supports, every interior source
admits escape for all disjoint placements and every far-to-near height
ratio above one. -/
theorem original_slopes_escape_all_interior_sources {ms : Fin 4 → Mirror} {K x y : ℝ}
    (geo : Layout ms (-(3/5)) (17/10) 1 K) (yPos : 0<y) (below : y<1)
    (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  by_cases low : K≤123/40
  · exact ObtuseUnfoldedApexReturn.original_slopes_escape_outside_intermediate_heights
      geo (.inl low) yPos below left right disjoint
  by_cases high : (23/5:ℝ)<K
  · exact original_slopes_escape_above_23_5 geo high yPos below left right disjoint
  by_contra trapped
  obtain ⟨leftTop,farLeft,farRight⟩ :=
    original_slopes_trap_requires_wide_mirrors geo yPos below left right disjoint trapped
  obtain ⟨rightLo,rightCover⟩ :=
    original_slopes_trap_requires_low_right_endpoint geo yPos below left right disjoint trapped
  have rightTop := original_slopes_trap_requires_high_right_top geo yPos below left right disjoint trapped
  have noFan := no_fan_of_no_escape trapped
  obtain ⟨_,_,projection⟩ := corners_of_no_fan geo (by norm_num) (by norm_num)
    yPos below (by norm_num) left right disjoint noFan
  have nearHi := ObtuseApexDeparture.near_right_extent_of_no_fan geo
    (by norm_num) (by norm_num) (by norm_num) yPos below left right disjoint noFan
  have nearCoversX : x≤max (ms 2).startPoint.1 (ms 2).endPoint.1 := by
    have reaches := ((ObtuseCornerReduction.horizontal_closed geo.near _).mp projection).2
    refine (le_add_of_nonneg_right (div_nonneg (mul_nonneg (sub_nonneg.mpr below.le) ?_) ?_)).trans reaches
    · linarith only [right,below,geo.heights]
    · linarith only [below,geo.heights]
  apply trapped
  apply original_slopes_escape_by_corner geo yPos below left right disjoint
  intro _ _ beyond apex nearLo nearStart
  have yLo : (1144/1167:ℝ)≤y := by linarith only [beyond,right]
  have ratioLo : (286/175:ℝ)≤x/y :=
    (le_div_iff₀ yPos).mpr (by linarith only [beyond,below])
  have ratioHi : x/y≤(17/10:ℝ) := (div_le_iff₀ yPos).mpr right.le
  have nearEnd : (band.ratioLower:ℝ)*(band.sourceLower:ℝ)≤max (ms 2).startPoint.1 (ms 2).endPoint.1 := by
    have xBound := ((le_div_iff₀ yPos).mp ratioLo)
    exact (by
      norm_num [band,Rat.cast_div]
      linarith only [xBound,yLo] : (band.ratioLower:ℝ)*(band.sourceLower:ℝ)≤x).trans nearCoversX
  refine certificate_escape geo (lt_of_not_ge low) (le_of_not_gt high) yPos
    yLo below.le ratioLo ratioHi ?_ ?_
  · intro u hEq
    exact geometry_fits geo hEq apex leftTop.le rightLo.le rightCover.le rightTop.le
      nearLo nearStart nearEnd (by simpa using nearHi.le) farLeft.le farRight.le
  · intro z hz
    have level := ObtuseDirectTipAim.level_at_closed_point geo.near hz
    have atNear : (z.1,1)∈(ms 2).closedSegment := by
      simpa only [←level,Prod.eta] using hz
    exact (((ObtuseCornerReduction.horizontal_closed geo.near _).mp atNear).2.trans (by simpa using nearHi.le))

#print axioms original_slopes_escape_all_interior_sources

/-- The result at the original tilted supports in arbitrary length units. -/
theorem original_slopes_escape_all_interior_sources_scaled
    {ms : Fin 4 → Mirror} {H K x y : ℝ}
    (geo : Layout ms (-(3/5)) (17/10) H K) (yPos : 0<y) (below : y<H)
    (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have Hpos := yPos.trans below
  let frame := AdaptiveApex.normalizationFrame H Hpos
  let scene (i : Fin 4) := frame.mirror (ms i)
  have point (z : Point) : frame.point z=(z.1/H,z.2/H) := AdaptiveApex.normalized_point H Hpos z
  have tilt {m : Mirror} {s : ℝ} (line : side m s 0) : side (frame.mirror m) s 0 := by
    change (frame.point m.startPoint).1=s*(frame.point m.startPoint).2+0 ∧
      (frame.point m.endPoint).1=s*(frame.point m.endPoint).2+0
    rw [point,point]
    constructor
    · dsimp only
      rw [line.1,add_zero,add_zero,mul_div_assoc]
    · dsimp only
      rw [line.2,add_zero,add_zero,mul_div_assoc]
  have flat {m : Mirror} {h : ℝ} (line : base m h) : base (frame.mirror m) (h/H) := by
    change (frame.point m.startPoint).2=h/H ∧ (frame.point m.endPoint).2=h/H
    rw [point,point]
    exact ⟨congrArg (fun v : ℝ => v/H) line.1,congrArg (fun v : ℝ => v/H) line.2⟩
  have mapped : Layout scene (-(3/5)) (17/10) 1 (K/H) := by
    refine ⟨tilt geo.left,tilt geo.right,?_,flat geo.far,?_⟩
    · simpa [Hpos.ne'] using flat geo.near
    · simpa [Hpos.ne'] using div_lt_div_of_pos_right geo.heights Hpos
  have leftMapped : (-(3/5))*(y/H)<x/H := by
    rw [←mul_div_assoc]
    exact div_lt_div_of_pos_right left Hpos
  have rightMapped : x/H<(17/10)*(y/H) := by
    rw [←mul_div_assoc]
    exact div_lt_div_of_pos_right right Hpos
  have disjointMapped (i j : Fin 4) (different : i≠j) : Disjoint (scene i).closedSegment (scene j).closedSegment :=
    (MirrorFrame.map_disjoint frame (ms i) (ms j)).mpr (disjoint i j different)
  obtain ⟨w,moving,escape⟩ := original_slopes_escape_all_interior_sources mapped
    (div_pos yPos Hpos) ((div_lt_one Hpos).mpr below) leftMapped rightMapped disjointMapped
  obtain ⟨v,vel⟩ := MirrorFrame.vector_surj frame w
  refine ⟨v,(MirrorFrame.vector_ne_zero_iff frame v).mp (by rwa [vel]),?_⟩
  apply (MirrorTipFrame.map_tip_escape_iff frame ms ⟨(x,y),v⟩).mp
  have rayMap : frame.ray ⟨(x,y),v⟩=(⟨(x/H,y/H),w⟩ : Ray) := by
    change (⟨frame.point (x,y),frame.vector v⟩ : Ray)=_
    rw [point,vel]
  rwa [rayMap]

#print axioms original_slopes_escape_all_interior_sources_scaled

end OMA.S_mo_286155.ObtuseAllOriginalSlopesEscape
