import ObtuseIntermediateProbeEscape

namespace OMA.S_mo_286155.ObtuseTallEndpointBounds

open TrapezoidBase ObtuseWedgePhase MirrorInteriorLeg MirrorEndpointEvents MirrorTipConventions
open AdaptiveApex ReflectingCornerEscapeFan ObtuseApexEscapeFan ObtuseApexDeparture ObtuseHorizontalProbe
open ObtuseDirectTipAim ObtuseDirectTipEscape ObtuseIntermediateProbeEscape

private def globalEndpointCovers : EndpointConstraints :=
  { rightLowerCover := some (31/200)
    rightUpperCover := some (4/5)
    leftUpperCover := some (13/20)
    farLowerCover := some (-(1/5))
    farUpperCover := some (5/4) }

private def shortRightTop : EndpointConstraints :=
  { globalEndpointCovers with rightCeiling := some (17/20) }

private def shortLeftTop : EndpointConstraints :=
  { globalEndpointCovers with leftCeiling := some (17/20) }

private def shortFarLeft : EndpointConstraints :=
  { globalEndpointCovers with farFloor := some (-(7/20)) }

private def shortFarRight : EndpointConstraints :=
  { globalEndpointCovers with farCeiling := some (27/20) }

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem short_right_top_checked :
    (cornerEndpointBox (41/10) 0 shortRightTop (-498) 48).BothCertified := by
  constructor
  · unfold ProbeBox.NearCertified
    decide +kernel
  · unfold ProbeBox.FarCertified
    decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem short_left_top_checked :
    (cornerEndpointBox (21/5) 0 shortLeftTop (-466) (-181)).BothCertified := by
  constructor
  · unfold ProbeBox.NearCertified
    decide +kernel
  · unfold ProbeBox.FarCertified
    decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem short_far_left_checked :
    (cornerEndpointBox (21/5) 0 shortFarLeft (-466) (-181)).BothCertified := by
  constructor
  · unfold ProbeBox.NearCertified
    decide +kernel
  · unfold ProbeBox.FarCertified
    decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem short_far_right_checked :
    (cornerEndpointBox (41/10) 0 shortFarRight (-498) 48).BothCertified := by
  constructor
  · unfold ProbeBox.NearCertified
    decide +kernel
  · unfold ProbeBox.FarCertified
    decide +kernel

private theorem escape_with_tall_endpoint_certificate
    {ms : Fin 4 → Mirror} {K x y : ℝ} {limits : EndpointConstraints} {low tx ty : ℚ}
    (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (heightMin : (3:ℝ)≤(low:ℝ)) (height : (low:ℝ)<K)
    (yPos : 0<y) (below : y<1) (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (fits : limits.Fits ms K) (checked : (cornerEndpointBox low 0 limits tx ty).BothCertified) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  apply original_slopes_escape_by_corner geo yPos below left right disjoint
  intro _ heightHi beyond apex nearLo nearHi
  exact corner_endpoint_escape geo heightMin height heightHi below beyond right apex
    nearLo nearHi (fun nonnegative => by simpa using nonnegative)
    fits checked.1 checked.2 disjoint

private theorem global_endpoint_covers_fit
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (yPos : 0<y) (below : y<1) (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (trapped : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    globalEndpointCovers.Fits ms K := by
  have lower := (original_slopes_trap_requires_low_right_endpoint geo yPos below left right disjoint trapped).2
  have upper := original_slopes_trap_requires_high_right_top geo yPos below left right disjoint trapped
  obtain ⟨leftTop,farLeft,farRight⟩ := original_slopes_trap_requires_wide_mirrors geo yPos below
    left right disjoint trapped
  refine ⟨by simp [globalEndpointCovers],by simp [globalEndpointCovers],
    by simp [globalEndpointCovers],by simp [globalEndpointCovers],?_,?_,?_,?_,?_⟩
  · intro a eq
    have same : (31/200:ℚ)=a := Option.some.inj eq
    subst a
    simpa [Rat.cast_div] using lower.le
  · intro a eq
    have same : (4/5:ℚ)=a := Option.some.inj eq
    subst a
    simpa [Rat.cast_div] using upper.le
  · intro a eq
    have same : (13/20:ℚ)=a := Option.some.inj eq
    subst a
    simpa [Rat.cast_div] using leftTop.le
  · intro a eq
    have same : (-(1/5):ℚ)=a := Option.some.inj eq
    subst a
    simpa [Rat.cast_neg,Rat.cast_div] using farLeft.le
  · intro a eq
    have same : (5/4:ℚ)=a := Option.some.inj eq
    subst a
    simpa [Rat.cast_div] using farRight.le

/-- Above a far height of 4.1, a trapping layout at the original
tilts reaches above 17K/20 on the right, and past 27K/20 horizontally
on the far mirror. -/
theorem original_slopes_tall_trap_requires_wider_right_side
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (height : (41/10:ℝ)<K)
    (yPos : 0<y) (below : y<1) (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (trapped : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    (17/20:ℝ)*K<max (ms 1).startPoint.2 (ms 1).endPoint.2 ∧
      (27/20:ℝ)*K<max (ms 3).startPoint.1 (ms 3).endPoint.1 := by
  have base := global_endpoint_covers_fit geo yPos below left right disjoint trapped
  have low : ((41/10:ℚ):ℝ)<K := by simpa [Rat.cast_div] using height
  constructor
  · by_contra! cap
    apply trapped
    refine escape_with_tall_endpoint_certificate geo (by norm_num [Rat.cast_div]) low
      yPos below left right disjoint ?_ short_right_top_checked
    refine ⟨base.leftCeiling,?_,base.farFloor,base.farCeiling,
      base.rightLowerCover,base.rightUpperCover,base.leftUpperCover,base.farLowerCover,base.farUpperCover⟩
    intro a eq
    have same : (17/20:ℚ)=a := Option.some.inj eq
    subst a
    simpa [Rat.cast_div] using cap
  · by_contra! cap
    apply trapped
    refine escape_with_tall_endpoint_certificate geo (by norm_num [Rat.cast_div]) low
      yPos below left right disjoint ?_ short_far_right_checked
    refine ⟨base.leftCeiling,base.rightCeiling,base.farFloor,?_,
      base.rightLowerCover,base.rightUpperCover,base.leftUpperCover,base.farLowerCover,base.farUpperCover⟩
    intro a eq
    have same : (27/20:ℚ)=a := Option.some.inj eq
    subst a
    simpa [Rat.cast_div] using cap

/-- Above a far height of 4.2, a trapping layout at the original
tilts reaches above 17K/20 on the left, and past -7K/20 horizontally
on the far mirror. -/
theorem original_slopes_tall_trap_requires_wider_left_side
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (height : (21/5:ℝ)<K)
    (yPos : 0<y) (below : y<1) (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (trapped : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    (17/20:ℝ)*K<max (ms 0).startPoint.2 (ms 0).endPoint.2 ∧
      min (ms 3).startPoint.1 (ms 3).endPoint.1<(-(7/20):ℝ)*K := by
  have base := global_endpoint_covers_fit geo yPos below left right disjoint trapped
  have low : ((21/5:ℚ):ℝ)<K := by simpa [Rat.cast_div] using height
  constructor
  · by_contra! cap
    apply trapped
    refine escape_with_tall_endpoint_certificate geo (by norm_num [Rat.cast_div]) low
      yPos below left right disjoint ?_ short_left_top_checked
    refine ⟨?_,base.rightCeiling,base.farFloor,base.farCeiling,
      base.rightLowerCover,base.rightUpperCover,base.leftUpperCover,base.farLowerCover,base.farUpperCover⟩
    intro a eq
    have same : (17/20:ℚ)=a := Option.some.inj eq
    subst a
    simpa [Rat.cast_div] using cap
  · by_contra! cut
    apply trapped
    refine escape_with_tall_endpoint_certificate geo (by norm_num [Rat.cast_div]) low
      yPos below left right disjoint ?_ short_far_left_checked
    refine ⟨base.leftCeiling,base.rightCeiling,?_,base.farCeiling,
      base.rightLowerCover,base.rightUpperCover,base.leftUpperCover,base.farLowerCover,base.farUpperCover⟩
    intro a eq
    have same : (-(7/20):ℚ)=a := Option.some.inj eq
    subst a
    simpa [Rat.cast_neg,Rat.cast_div] using cut

/-- At each far corner, a trapping layout has a gap on the tilted
mirror's side or on the far mirror's side. -/
theorem original_slopes_trap_requires_far_corner_gaps
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (yPos : 0<y) (below : y<1) (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (trapped : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    (max (ms 0).startPoint.2 (ms 0).endPoint.2<K ∨
      (-(3/5):ℝ)*K<min (ms 3).startPoint.1 (ms 3).endPoint.1) ∧
    (max (ms 1).startPoint.2 (ms 1).endPoint.2<K ∨
      max (ms 3).startPoint.1 (ms 3).endPoint.1<(17/10:ℝ)*K) := by
  have apex : (0,0)∈(ms 0).closedSegment := by
    by_contra missing
    exact trapped (ObtuseUnfoldedApexReturn.original_slopes_escape_without_left_apex_all_spacings
      geo yPos below left right missing disjoint)
  have rightLo := (original_slopes_trap_requires_low_right_endpoint geo yPos below left right disjoint trapped).2
  obtain ⟨_,farLo,farHi⟩ := original_slopes_trap_requires_wide_mirrors geo yPos below left right disjoint trapped
  have height := geo.heights
  constructor
  · by_contra! overlap
    have leftCorner := tilted_closed geo.left
      ((height_range apex).1.trans (by linarith only [height])) overlap.1
    have farCorner := (ObtuseCornerReduction.horizontal_closed geo.far _).mpr
      ⟨overlap.2,by linarith only [height,farHi]⟩
    exact Set.disjoint_left.mp (disjoint 0 3 (by decide)) leftCorner farCorner
  · by_contra! overlap
    have rightCorner := tilted_closed geo.right (by linarith only [height,rightLo]) overlap.1
    have farCorner := (ObtuseCornerReduction.horizontal_closed geo.far _).mpr
      ⟨by linarith only [height,farLo],overlap.2⟩
    exact Set.disjoint_left.mp (disjoint 1 3 (by decide)) rightCorner farCorner

#print axioms original_slopes_tall_trap_requires_wider_right_side
#print axioms original_slopes_tall_trap_requires_wider_left_side
#print axioms original_slopes_trap_requires_far_corner_gaps

private def tallerEndpointCovers : EndpointConstraints :=
  { rightLowerCover := some (31/200)
    rightUpperCover := some (17/20)
    leftUpperCover := some (17/20)
    farLowerCover := some (-(7/20))
    farUpperCover := some (27/20) }

private def higherRightCap : EndpointConstraints :=
  { tallerEndpointCovers with rightCeiling := some (9/10) }

private def higherLeftCap : EndpointConstraints :=
  { tallerEndpointCovers with leftCeiling := some (9/10) }

private def higherFarLeftBound : EndpointConstraints :=
  { tallerEndpointCovers with farFloor := some (-(2/5)) }

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem higher_right_cap_checked :
    (cornerEndpointBox (23/5) 0 higherRightCap (-494) (-82)).BothCertified := by
  constructor
  · unfold ProbeBox.NearCertified
    decide +kernel
  · unfold ProbeBox.FarCertified
    decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem higher_left_cap_checked :
    (cornerEndpointBox (23/5) 0 higherLeftCap (-465) (-185)).BothCertified := by
  constructor
  · unfold ProbeBox.NearCertified
    decide +kernel
  · unfold ProbeBox.FarCertified
    decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem higher_far_left_checked :
    (cornerEndpointBox (23/5) 0 higherFarLeftBound (-465) (-185)).BothCertified := by
  constructor
  · unfold ProbeBox.NearCertified
    decide +kernel
  · unfold ProbeBox.FarCertified
    decide +kernel

private theorem taller_endpoint_covers_fit
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (height : (21/5:ℝ)<K)
    (yPos : 0<y) (below : y<1) (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (trapped : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    tallerEndpointCovers.Fits ms K := by
  have base := global_endpoint_covers_fit geo yPos below left right disjoint trapped
  obtain ⟨rightTop,farRight⟩ := original_slopes_tall_trap_requires_wider_right_side geo
    (by linarith only [height]) yPos below left right disjoint trapped
  obtain ⟨leftTop,farLeft⟩ := original_slopes_tall_trap_requires_wider_left_side geo height
    yPos below left right disjoint trapped
  refine ⟨base.leftCeiling,base.rightCeiling,base.farFloor,base.farCeiling,base.rightLowerCover,?_,?_,?_,?_⟩
  · intro a eq
    have same : (17/20:ℚ)=a := Option.some.inj eq
    subst a
    simpa [Rat.cast_div] using rightTop.le
  · intro a eq
    have same : (17/20:ℚ)=a := Option.some.inj eq
    subst a
    simpa [Rat.cast_div] using leftTop.le
  · intro a eq
    have same : (-(7/20):ℚ)=a := Option.some.inj eq
    subst a
    simpa [Rat.cast_neg,Rat.cast_div] using farLeft.le
  · intro a eq
    have same : (27/20:ℚ)=a := Option.some.inj eq
    subst a
    simpa [Rat.cast_div] using farRight.le

/-- Above a far height of 4.6, a trapping layout at the original tilts
has both tilted mirror tops above nine tenths of the far height, and
its far mirror extends horizontally to the left of -2K/5. -/
theorem original_slopes_higher_trap_requires_tilted_tops_and_far_left
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (height : (23/5:ℝ)<K)
    (yPos : 0<y) (below : y<1) (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (trapped : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    (9/10:ℝ)*K<max (ms 1).startPoint.2 (ms 1).endPoint.2 ∧
    (9/10:ℝ)*K<max (ms 0).startPoint.2 (ms 0).endPoint.2 ∧
      min (ms 3).startPoint.1 (ms 3).endPoint.1<(-(2/5):ℝ)*K := by
  have base := taller_endpoint_covers_fit geo (by linarith only [height]) yPos below left right disjoint trapped
  have low : ((23/5:ℚ):ℝ)<K := by simpa [Rat.cast_div] using height
  refine ⟨?_,?_,?_⟩
  · by_contra! cap
    apply trapped
    refine escape_with_tall_endpoint_certificate geo (by norm_num [Rat.cast_div]) low
      yPos below left right disjoint ?_ higher_right_cap_checked
    refine ⟨base.leftCeiling,?_,base.farFloor,base.farCeiling,base.rightLowerCover,
      base.rightUpperCover,base.leftUpperCover,base.farLowerCover,base.farUpperCover⟩
    intro a eq
    have same : (9/10:ℚ)=a := Option.some.inj eq
    subst a
    simpa [Rat.cast_div] using cap
  · by_contra! cap
    apply trapped
    refine escape_with_tall_endpoint_certificate geo (by norm_num [Rat.cast_div]) low
      yPos below left right disjoint ?_ higher_left_cap_checked
    refine ⟨?_,base.rightCeiling,base.farFloor,base.farCeiling,base.rightLowerCover,
      base.rightUpperCover,base.leftUpperCover,base.farLowerCover,base.farUpperCover⟩
    intro a eq
    have same : (9/10:ℚ)=a := Option.some.inj eq
    subst a
    simpa [Rat.cast_div] using cap
  · by_contra! cut
    apply trapped
    refine escape_with_tall_endpoint_certificate geo (by norm_num [Rat.cast_div]) low
      yPos below left right disjoint ?_ higher_far_left_checked
    refine ⟨base.leftCeiling,base.rightCeiling,?_,base.farCeiling,base.rightLowerCover,
      base.rightUpperCover,base.leftUpperCover,base.farLowerCover,base.farUpperCover⟩
    intro a eq
    have same : (-(2/5):ℚ)=a := Option.some.inj eq
    subst a
    simpa [Rat.cast_neg,Rat.cast_div] using cut

#print axioms original_slopes_higher_trap_requires_tilted_tops_and_far_left

end OMA.S_mo_286155.ObtuseTallEndpointBounds
