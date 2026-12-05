import ObtuseAdaptiveApexScaled

namespace OMA.S_mo_286155.ObtuseNearApexEscape

open TrapezoidBase ObtuseWedgePhase MirrorEndpointEvents MirrorTipConventions
open MirrorInteriorLeg ObtuseDirectTipAim ObtuseDirectApexRegion AdaptiveApex

/-- The descending leg from the near mirror has its first closed hit
at the apex. -/
theorem apex_contact_from_near {ms : Fin 4 → Mirror} {k q H K a b : ℝ}
    (geo : Layout ms (-k) q H K) (hPos : 0<H) (bPos : 0<b)
    (left : (-k)*H<a) (right : a<q*H) (apex : (0,0)∈(ms 0).closedSegment) :
    let r : Ray := ⟨(a,H),(-(b*a/H),-b)⟩
    advance r.origin r.direction (H/b)=(0,0) ∧ ClosedFirst ms r 0 (H/b) := by
  let r : Ray := ⟨(a,H),(-(b*a/H),-b)⟩
  let t := H/b
  have tPos : 0<t := div_pos hPos bPos
  have left' : (-k)*b<b*a/H := by
    apply (lt_div_iff₀ hPos).mpr
    nlinarith only [mul_lt_mul_of_pos_right left bPos]
  have land : advance r.origin r.direction t=(0,0) := by
    apply Prod.ext <;> dsimp [r,t,advance] <;> field_simp [hPos.ne',bPos.ne'] <;> ring
  have transverse : sideValue (-k) r.direction≠0 := by
    dsimp [sideValue,r]
    linarith only [left']
  have stop : InTriangle (-k) q H (0,0) := by simp [InTriangle,sideValue,hPos.le]
  have contact : ClosedContact r (ms 0) t :=
    ⟨tPos,land.symm ▸ apex,transverse_to_tilt geo.left transverse⟩
  have first := first_of_leg geo contact ⟨(sub_pos.mpr left).le,(sub_neg.mpr right).le,le_rfl⟩
    (land.symm ▸ stop) (Or.inl (sub_pos.mpr left)) (Or.inl (sub_neg.mpr right))
    (Or.inr (by rw [land]; exact hPos))
  exact ⟨land,first⟩

private theorem reflected_ray_from_near_escapes {ms : Fin 4 → Mirror} {k q H K a b : ℝ}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qPos : 0<q) (wide : 1≤k*q)
    (hPos : 0<H) (bPos : 0<b) (left : (-k)*H<a) (right : a<q*H)
    (apex : (0,0)∈(ms 0).closedSegment) (cutoff : a≤sourceCutoff k q*H) :
    EscapesWithReflectingTips ms ⟨(a,H),(-(b*a/H),-b)⟩ := by
  let r : Ray := ⟨(a,H),(-(b*a/H),-b)⟩
  let t := H/b
  obtain ⟨land,first⟩ := apex_contact_from_near geo hPos bPos left right apex
  let w := reflected (ms 0) r.direction
  have afterward : afterHit r (ms 0) t=(⟨(0,0),w⟩ : Ray) := ray_eq land rfl
  apply ObtuseDirectTipEscape.reflect_and_escape first
  rw [afterward]
  have moving : w≠(0,0) := by
    intro still
    have twice : reflected (ms 0) w=r.direction := MirrorWordUnfold.mirror_involution _ _
    rw [still,show reflected (ms 0) ((0,0):Point)=(0,0) by simp [reflected,dot]] at twice
    have vertical := congrArg Prod.snd twice
    change 0= -b at vertical
    linarith only [bPos,vertical]
  by_cases down : w.2≤0
  · exact ReflectingApexDrift.escape_downward_from_apex geo hPos moving down
  · have up := lt_of_not_ge down
    have outward : 0≤sideValue q w := (outward_iff_cutoff geo.left wide).mpr
      ((div_le_iff₀ hPos).mpr (by nlinarith only [mul_le_mul_of_nonneg_right cutoff bPos.le]))
    have horizontal : q*|w.2|≤w.1 := by rw [abs_of_pos up]; exact sub_nonneg.mp outward
    have forward : 0<w.1 := (mul_pos qPos up).trans_le (sub_nonneg.mp outward)
    exact ReflectingApexDrift.escape_weak geo (neg_neg_of_pos kPos) qPos hPos
      (Or.inl rfl) forward horizontal

/-- An interior aim on the near support hits that mirror first, then
reverses the vertical component of velocity. -/
theorem near_contact_at {ms : Fin 4 → Mirror} {k q H K x y a : ℝ}
    (geo : Layout ms (-k) q H K) (below : y<H) (left : (-k)*y<x) (right : x<q*y)
    (aLeft : (-k)*H<a) (aRight : a<q*H) (near : (a,H)∈(ms 2).closedSegment) :
    let r : Ray := ⟨(x,y),(a-x,H-y)⟩
    ClosedFirst ms r 2 1 ∧ afterHit r (ms 2) 1=⟨(a,H),(a-x,-(H-y))⟩ := by
  let r : Ray := ⟨(x,y),(a-x,H-y)⟩
  have rise := sub_pos.mpr below
  have land : advance r.origin r.direction 1=(a,H) := by
    apply Prod.ext <;> dsimp [r,advance] <;> ring
  have contact : ClosedContact r (ms 2) 1 := ⟨one_pos,land.symm ▸ near,
    ObtuseReflectingFanCapReturn.transverse_to_horizontal geo.near rise.ne'⟩
  have first := first_of_leg geo contact ⟨(sub_pos.mpr left).le,(sub_neg.mpr right).le,below.le⟩
    (land.symm ▸ ⟨(sub_pos.mpr aLeft).le,(sub_neg.mpr aRight).le,le_rfl⟩)
    (Or.inl (sub_pos.mpr left)) (Or.inl (sub_neg.mpr right)) (Or.inl below)
  refine ⟨first,ray_eq land ?_⟩
  exact reflected_base geo.near _ _

theorem near_apex_aim_between_supports {k q H x y : ℝ}
    (kPos : 0<k) (qPos : 0<q) (yPos : 0<y) (below : y<H)
    (left : (-k)*y<x) (right : x<q*y) :
    let a := H*x/(2*H-y)
    (-k)*H<a ∧ a<q*H := by
  let a := H*x/(2*H-y)
  have hPos := yPos.trans below
  have tall : 0<2*H-y := by linarith only [hPos,below]
  have stretch : y<2*H-y := by linarith only [below]
  have aLeft : (-k)*H<a := by
    apply (lt_div_iff₀ tall).mpr
    have low := mul_lt_mul_of_neg_left stretch (neg_neg_of_pos kPos)
    nlinarith only [mul_lt_mul_of_pos_left (low.trans left) hPos]
  have aRight : a<q*H := by
    apply (div_lt_iff₀ tall).mpr
    have high := mul_lt_mul_of_pos_left stretch qPos
    nlinarith only [mul_lt_mul_of_pos_left (right.trans high) hPos]
  exact ⟨aLeft,aRight⟩

/-- The rising leg of the unfolded apex aim reaches the near mirror
first and reflects along the descending leg. -/
theorem near_contact_for_apex {ms : Fin 4 → Mirror} {k q H K x y : ℝ}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qPos : 0<q)
    (yPos : 0<y) (below : y<H) (left : (-k)*y<x) (right : x<q*y)
    (near : (H*x/(2*H-y),H)∈(ms 2).closedSegment) :
    let a := H*x/(2*H-y)
    let r : Ray := ⟨(x,y),(a-x,H-y)⟩
    (-k)*H<a ∧ a<q*H ∧ ClosedFirst ms r 2 1 ∧
      afterHit r (ms 2) 1=⟨(a,H),(-((H-y)*a/H),-(H-y))⟩ := by
  dsimp only
  let a := H*x/(2*H-y)
  let r : Ray := ⟨(x,y),(a-x,H-y)⟩
  have hPos := yPos.trans below
  have tall : 0<2*H-y := by linarith only [hPos,below]
  obtain ⟨aLeft,aRight⟩ := near_apex_aim_between_supports kPos qPos yPos below left right
  obtain ⟨first,after⟩ := near_contact_at geo below left right aLeft aRight near
  have afterward : afterHit r (ms 2) 1=(⟨(a,H),(-((H-y)*a/H),-(H-y))⟩ : Ray) := by
    rw [after]
    apply ray_eq
    · rfl
    · apply Prod.ext
      · let d := 2*H-y
        have hd : d≠0 := tall.ne'
        change H*x/d-x= -((H-y)*(H*x/d)/H)
        field_simp [hd,hPos.ne']
        dsimp [d]
        ring
      · rfl
  exact ⟨aLeft,aRight,first,afterward⟩

/-- Reflecting first at the near mirror changes the slope of the
subsequent apex aim from x/y to x/(2H-y). -/
theorem escape_via_near_and_apex {ms : Fin 4 → Mirror} {k q H K x y : ℝ}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qPos : 0<q) (wide : 1≤k*q)
    (yPos : 0<y) (below : y<H) (left : (-k)*y<x) (right : x<q*y)
    (apex : (0,0)∈(ms 0).closedSegment)
    (cutoff : x≤sourceCutoff k q*(2*H-y))
    (near : (H*x/(2*H-y),H)∈(ms 2).closedSegment) :
    let a := H*x/(2*H-y)
    EscapesWithReflectingTips ms ⟨(x,y),(a-x,H-y)⟩ := by
  dsimp only
  let a := H*x/(2*H-y)
  have hPos := yPos.trans below
  have rise := sub_pos.mpr below
  have tall : 0<2*H-y := by linarith only [hPos,below]
  have aCut : a≤sourceCutoff k q*H := by
    apply (div_le_iff₀ tall).mpr
    nlinarith only [mul_le_mul_of_nonneg_left cutoff hPos.le]
  obtain ⟨aLeft,aRight,first,afterward⟩ := near_contact_for_apex
    geo kPos qPos yPos below left right near
  apply ObtuseDirectTipEscape.reflect_and_escape first
  rw [afterward]
  exact reflected_ray_from_near_escapes geo kPos qPos wide hPos rise aLeft aRight apex aCut

/-- The far-corner aims force the near mirror to cover the aiming
point of the two-reflection path whenever it lies between them. -/
theorem escape_via_near_or_corner_aim {ms : Fin 4 → Mirror} {k q H K x y : ℝ}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qPos : 0<q) (wide : 1≤k*q)
    (yPos : 0<y) (below : y<H) (left : (-k)*y<x) (right : x<q*y)
    (apex : (0,0)∈(ms 0).closedSegment)
    (cutoff : x≤sourceCutoff k q*(2*H-y))
    (low : x+(H-y)*((-k)*K-x)/(K-y)≤H*x/(2*H-y))
    (high : H*x/(2*H-y)≤x+(H-y)*(q*K-x)/(K-y)) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  by_contra trap
  obtain ⟨_,l,r⟩ := ObtuseApexAllSpans.corners_of_trap geo (neg_neg_of_pos kPos) qPos
    yPos below (by nlinarith only [wide]) left right trap
  have covers := (ObtuseCornerReduction.horizontal_closed geo.near (H*x/(2*H-y))).mpr
    ⟨((ObtuseCornerReduction.horizontal_closed geo.near _).mp l).1.trans low,
      high.trans ((ObtuseCornerReduction.horizontal_closed geo.near _).mp r).2⟩
  apply trap
  refine ⟨(H*x/(2*H-y)-x,H-y),?_,?_⟩
  · exact fun still => (sub_pos.mpr below).ne' (congrArg Prod.snd still)
  · exact escape_via_near_and_apex geo kPos qPos wide yPos below left right apex cutoff covers

private theorem projection_difference {p H K x y : ℝ} (yPos : 0<y) (below : y<H)
    (levels : H<K) :
    x+(H-y)*(p*K-x)/(K-y)-H*x/(2*H-y) =
      (H-y)/(K-y)*(p*K+x/(2*H-y)*(K-2*H)) := by
  have hFar := (sub_pos.mpr (below.trans levels)).ne'
  let d := 2*H-y
  have hNear : d≠0 := (show 0<2*H-y by linarith only [yPos,below]).ne'
  change x+(H-y)*(p*K-x)/(K-y)-H*x/d = (H-y)/(K-y)*(p*K+x/d*(K-2*H))
  field_simp [hFar,hNear]
  dsimp [d]
  ring

/-- In the certified source and height region, the two far-corner projections
strictly bracket the near-mirror aim. -/
theorem projections_bracket_near_apex_aim {ms : Fin 4 → Mirror} {k q H K x y : ℝ}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qPos : 0<q)
    (yPos : 0<y) (below : y<H) (xLo : 0≤x) (right : x<q*y)
    (coverage : K≤2*H ∨ x≤k*(2*H-y)) :
    x+(H-y)*((-k)*K-x)/(K-y)<H*x/(2*H-y) ∧
      H*x/(2*H-y)<x+(H-y)*(q*K-x)/(K-y) := by
  have hPos := yPos.trans below
  have kHeight := hPos.trans geo.heights
  have tall : 0<2*H-y := by linarith only [hPos,below]
  have ratioLo : 0≤x/(2*H-y) := div_nonneg xLo tall.le
  have ratioRight : x/(2*H-y)≤q := (div_le_iff₀ tall).mpr
    (right.le.trans (mul_le_mul_of_nonneg_left (by linarith only [below]) qPos.le))
  have pos : 0<(H-y)/(K-y) := div_pos (sub_pos.mpr below)
    (sub_pos.mpr (below.trans geo.heights))
  constructor
  · apply sub_neg.mp
    rw [projection_difference yPos below geo.heights]
    apply mul_neg_of_pos_of_neg pos
    by_cases close : K≤2*H
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_neg_of_pos (neg_neg_of_pos kPos) kHeight)
        (mul_nonpos_of_nonneg_of_nonpos ratioLo (sub_nonpos.mpr close))
    · have cut := (div_le_iff₀ tall).mpr (coverage.resolve_left close)
      have bound := mul_le_mul_of_nonneg_right cut (sub_nonneg.mpr (le_of_not_ge close))
      nlinarith only [bound,mul_pos kPos hPos]
  · apply sub_pos.mp
    rw [projection_difference yPos below geo.heights]
    apply mul_pos pos
    by_cases close : K≤2*H
    · have bound := mul_le_mul_of_nonpos_right ratioRight (sub_nonpos.mpr close)
      nlinarith only [bound,mul_pos qPos (sub_pos.mpr geo.heights)]
    · exact add_pos_of_pos_of_nonneg (mul_pos qPos kHeight)
        (mul_nonneg ratioLo (sub_nonneg.mpr (le_of_not_ge close)))

/-- For a source on the vertical axis or to its right, either far
height or a source-angle bound guarantees the two-reflection aim is
between the necessary corner projections. -/
theorem escape_on_right_of_axis_via_near {ms : Fin 4 → Mirror} {k q H K x y : ℝ}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qPos : 0<q) (wide : 1≤k*q)
    (yPos : 0<y) (below : y<H) (xLo : 0≤x) (right : x<q*y)
    (apex : (0,0)∈(ms 0).closedSegment)
    (cutoff : x≤sourceCutoff k q*(2*H-y))
    (coverage : K≤2*H ∨ x≤k*(2*H-y)) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  obtain ⟨low,high⟩ :=
    projections_bracket_near_apex_aim geo kPos qPos yPos below xLo right coverage
  exact escape_via_near_or_corner_aim geo kPos qPos wide yPos below
    ((mul_neg_of_neg_of_pos (neg_neg_of_pos kPos) yPos).trans_le xLo)
    right apex cutoff low.le high.le

/-- The reflected near-mirror route also covers an apex on the right
mirror, including sources beyond the direct apex cutoff. -/
theorem escape_with_right_apex {ms : Fin 4 → Mirror} {k q H K x y : ℝ}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qPos : 0<q) (wide : 1≤k*q)
    (yPos : 0<y) (below : y<H) (left : (-k)*y<x) (right : x<q*y)
    (apex : (0,0)∈(ms 1).closedSegment)
    (source : -x≤sourceCutoff q k*y ∨
      (x≤0 ∧ -x≤sourceCutoff q k*(2*H-y) ∧ (K≤2*H ∨ -x≤q*(2*H-y)))) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  let frame := ObtuseCornerReduction.flip
  let scene (i : Fin 4) := frame.mirror (ms (ObtuseApexAllSpans.swap i))
  have reflectedGeo : Layout scene (-q) k H K := by
    simpa only [neg_neg] using
      (show Layout scene (-q) (-(-k)) H K from
        ⟨ObtuseCornerReduction.flip_line geo.right,ObtuseCornerReduction.flip_line geo.left,
          ObtuseCornerReduction.flip_base geo.near,ObtuseCornerReduction.flip_base geo.far,geo.heights⟩)
  have reflectedApex : (0,0)∈(scene 0).closedSegment := by
    have maps := (MirrorFrame.map_closedSegment frame ((0,0):Point) (ms 1)).mpr apex
    simpa [scene,frame,ObtuseApexAllSpans.swap,ObtuseCornerReduction.flip_point] using maps
  have left' : (-q)*y< -x := by nlinarith only [right]
  have right' : -x<k*y := by nlinarith only [left]
  have wide' : 1≤q*k := by nlinarith only [wide]
  have result : ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips scene ⟨(-x,y),v⟩ := by
    rcases source with direct | ⟨sign,cutoff,coverage⟩
    · refine ⟨(x,-y),fun stop => yPos.ne' (neg_eq_zero.mp (congrArg Prod.snd stop)),?_⟩
      simpa only [neg_neg] using escape_of_cutoff reflectedGeo qPos kPos (yPos.trans below)
        wide' yPos below left' right' reflectedApex direct
    · exact escape_on_right_of_axis_via_near reflectedGeo qPos kPos wide' yPos below
        (neg_nonneg.mpr sign) right' reflectedApex cutoff coverage
  obtain ⟨v,active,escapes⟩ := result
  let u : Point := (-v.1,v.2)
  have moving : u≠(0,0) := by
    intro still
    apply active
    have horizontal := congrArg Prod.fst still
    have vertical := congrArg Prod.snd still
    exact Prod.ext (neg_eq_zero.mp horizontal) vertical
  refine ⟨u,moving,(MirrorTipFrame.map_tip_escape_iff frame ms _).mp ?_⟩
  have maps : frame.ray ⟨(x,y),u⟩=(⟨(-x,y),v⟩ : Ray) := by
    unfold MirrorFrame.Frame.ray
    rw [ObtuseCornerReduction.flip_point,ObtuseCornerReduction.flip_vector]
    simp [u]
  rw [maps]
  exact ObtuseApexAllSpans.reindex_escape escapes

theorem small_tilt_cutoff_pos {k q : ℝ} (qPos : 0<q) (qHi : q≤1)
    (kPos : 0<k) (wide : 1≤k*q) : 0<sourceCutoff q k := by
  unfold sourceCutoff
  have sum : 0≤1+q := by linarith only [qPos]
  have qSquare : q*q≤1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr qHi) sum]
  exact div_pos
    (by nlinarith only [qPos,mul_nonneg kPos.le (sub_nonneg.mpr qSquare)])
    (by nlinarith only [wide,sq_nonneg q])

/-- An explicit region next to the apex admits an escape for every
choice of the four segment lengths and for every apex placement. -/
theorem escape_near_apex_independent_of_placement {ms : Fin 4 → Mirror} {k q H K x y : ℝ}
    (geo : Layout ms (-k) q H K) (large : 35≤k) (qPos : 0<q) (qHi : q≤1)
    (wide : 1≤k*q) (yPos : 0<y) (below : y<H) (left : (-k)*y<x) (right : x<q*y)
    (nearLeft : k*y≤q*(2*H-y)) (nearCutoff : k*y≤sourceCutoff q k*(2*H-y))
    (disjoint : Disjoint (ms 0).closedSegment (ms 1).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have kPos : 0<k := by linarith only [large]
  have hPos := yPos.trans below
  by_cases leftApex : (0,0)∈(ms 0).closedSegment
  · have product := mul_le_mul_of_nonneg_right qHi
      (show 0≤2*H-y by linarith only [hPos,below])
    have sourceLow : y≤2*H/3 := by
      nlinarith only [nearLeft,product,mul_nonneg (show 0≤k-2 by linarith only [large]) yPos.le]
    exact escape_large_tilt_triangle geo hPos large qPos qHi (by nlinarith only [wide]) yPos
      below (Or.inr sourceLow) left right leftApex
  by_cases rightApex : (0,0)∈(ms 1).closedSegment
  · apply escape_with_right_apex geo kPos qPos wide yPos below left right rightApex
    by_cases sign : x≤0
    · have room : -x≤k*y := by linarith only [left]
      exact Or.inr ⟨sign,room.trans nearCutoff,Or.inr (room.trans nearLeft)⟩
    · exact Or.inl ((neg_nonpos.mpr (le_of_not_ge sign)).trans
        (mul_pos (small_tilt_cutoff_pos qPos qHi kPos wide) yPos).le)
  · obtain ⟨δ,δPos,σ,_,fan⟩ := ObtuseApexEscapeFan.open_escape_fan_of_apex_not_interior
      geo yPos below left right
      (fun ha => leftApex (MirrorSeparation.reflecting_closed ha))
      (fun ha => rightApex (MirrorSeparation.reflecting_closed ha)) disjoint
    have half : δ/2∈Set.Ioo (0:ℝ) δ := ⟨by linarith only [δPos],by linarith only [δPos]⟩
    refine ⟨(σ*(δ/2)-x,-y),fun still => yPos.ne' (neg_eq_zero.mp (congrArg Prod.snd still)),?_⟩
    exact (fan (δ/2) half).1

#print axioms escape_via_near_and_apex
#print axioms escape_on_right_of_axis_via_near
#print axioms escape_with_right_apex
#print axioms escape_near_apex_independent_of_placement

end OMA.S_mo_286155.ObtuseNearApexEscape
