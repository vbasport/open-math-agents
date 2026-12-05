import ObtuseTallEndpointBounds

namespace OMA.S_mo_286155.ObtuseFarCornerBounds

open TrapezoidBase MirrorInteriorLeg MirrorTipConventions ObtuseIntermediateProbeEscape ObtuseTallEndpointBounds

private def highestEndpointCovers : EndpointConstraints :=
  { rightLowerCover := some (31/200)
    rightUpperCover := some (9/10)
    leftUpperCover := some (9/10)
    farLowerCover := some (-(2/5))
    farUpperCover := some (27/20) }

private def upperSourceCornerBox (limits : EndpointConstraints) (rightFloor tx ty : ℚ) : ProbeBox :=
  ⟨⟨5,3/5⟩,33/20,17/10,989/1000,1,1/25,rightFloor,some (.const tx,.const ty),limits⟩

private def wideLeft : EndpointConstraints :=
  { highestEndpointCovers with leftCeiling := some (23/25) }

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem wideLeft_checked : (cornerEndpointBox (23/5) 0 wideLeft (-464) (-187)).BothCertified := by
  constructor
  · unfold ProbeBox.NearCertified
    decide +kernel
  · unfold ProbeBox.FarCertified
    decide +kernel

private def wideFarLeft : EndpointConstraints :=
  { highestEndpointCovers with farFloor := some (-(9/20)) }

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem wideFarLeft_checked : (cornerEndpointBox (23/5) 0 wideFarLeft (-464) (-187)).BothCertified := by
  constructor
  · unfold ProbeBox.NearCertified
    decide +kernel
  · unfold ProbeBox.FarCertified
    decide +kernel

private def upperLeft : EndpointConstraints :=
  { highestEndpointCovers with leftCeiling := some (24/25) }

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem upperLeft_checked : (upperSourceCornerBox upperLeft 0 (-(46252/100)) (-(18992/100))).BothCertified := by
  constructor
  · unfold ProbeBox.NearCertified
    decide +kernel
  · unfold ProbeBox.FarCertified
    decide +kernel

private def upperRight : EndpointConstraints :=
  { highestEndpointCovers with rightCeiling := some (49/50) }

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem upperRight_checked : (upperSourceCornerBox upperRight 0 (-(49413/100)) (-(764/10))).BothCertified := by
  constructor
  · unfold ProbeBox.NearCertified
    decide +kernel
  · unfold ProbeBox.FarCertified
    decide +kernel

private def upperFarLeft : EndpointConstraints :=
  { highestEndpointCovers with farFloor := some (-(14/25)) }

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem upperFarLeft_checked : (upperSourceCornerBox upperFarLeft 0 (-(46135/100)) (-(19276/100))).BothCertified := by
  constructor
  · unfold ProbeBox.NearCertified
    decide +kernel
  · unfold ProbeBox.FarCertified
    decide +kernel

private theorem highest_endpoint_covers_fit
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (height : (23/5:ℝ)<K)
    (yPos : 0<y) (below : y<1) (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (trapped : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    highestEndpointCovers.Fits ms K := by
  have lower := (original_slopes_trap_requires_low_right_endpoint geo yPos below left right disjoint trapped).2
  obtain ⟨rightTop,leftTop,farLeft⟩ := original_slopes_higher_trap_requires_tilted_tops_and_far_left
    geo height yPos below left right disjoint trapped
  have farRight := (original_slopes_tall_trap_requires_wider_right_side geo
    (by linarith only [height]) yPos below left right disjoint trapped).2
  refine ⟨by simp [highestEndpointCovers],by simp [highestEndpointCovers],
    by simp [highestEndpointCovers],by simp [highestEndpointCovers],?_,?_,?_,?_,?_⟩
  · intro a eq
    have same : (31/200:ℚ)=a := Option.some.inj eq
    subst a
    simpa [Rat.cast_neg,Rat.cast_div] using lower.le
  · intro a eq
    have same : (9/10:ℚ)=a := Option.some.inj eq
    subst a
    simpa [Rat.cast_neg,Rat.cast_div] using rightTop.le
  · intro a eq
    have same : (9/10:ℚ)=a := Option.some.inj eq
    subst a
    simpa [Rat.cast_neg,Rat.cast_div] using leftTop.le
  · intro a eq
    have same : (-(2/5):ℚ)=a := Option.some.inj eq
    subst a
    simpa [Rat.cast_neg,Rat.cast_div] using farLeft.le
  · intro a eq
    have same : (27/20:ℚ)=a := Option.some.inj eq
    subst a
    simpa [Rat.cast_neg,Rat.cast_div] using farRight.le

private theorem escape_with_wide_certificate
    {ms : Fin 4 → Mirror} {K x y : ℝ} {limits : EndpointConstraints} {tx ty : ℚ}
    (geo : Layout ms (-(3/5)) (17/10) 1 K) (height : (23/5:ℝ)<K)
    (yPos : 0<y) (below : y<1) (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (fits : limits.Fits ms K) (checked : (cornerEndpointBox (23/5) 0 limits tx ty).BothCertified) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  apply original_slopes_escape_by_corner geo yPos below left right disjoint
  intro _ heightHi beyond apex nearLo nearHi
  exact corner_endpoint_escape geo (by norm_num [Rat.cast_div]) (by simpa [Rat.cast_div] using height)
    heightHi below beyond right apex nearLo nearHi (fun h => by simpa using h)
    fits checked.1 checked.2 disjoint

private theorem escape_with_upper_certificate
    {ms : Fin 4 → Mirror} {K x y : ℝ} {limits : EndpointConstraints} {rightFloor tx ty : ℚ}
    (geo : Layout ms (-(3/5)) (17/10) 1 K) (height : 5<K)
    (yLo : (989/1000:ℝ)≤y) (ratioLo : (33/20:ℝ)≤x/y)
    (yPos : 0<y) (below : y<1) (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (fits : limits.Fits ms K)
    (rightMin : 0≤min (ms 1).startPoint.2 (ms 1).endPoint.2 →
      (rightFloor:ℝ)≤min (ms 1).startPoint.2 (ms 1).endPoint.2)
    (checked : (upperSourceCornerBox limits rightFloor tx ty).BothCertified) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  apply original_slopes_escape_by_corner geo yPos below left right disjoint
  intro _ heightHi _ apex nearLo nearHi
  have xBound : ((33/20)*(989/1000):ℝ)≤x :=
    (mul_le_mul_of_nonneg_left yLo (by norm_num)).trans ((le_div_iff₀ yPos).mp ratioLo)
  have ratioHi : x/y≤(17/10:ℝ) := (div_le_iff₀ yPos).mpr right.le
  refine intermediate_box_escapes_with_certificate (b := upperSourceCornerBox limits rightFloor tx ty) geo
    (by linarith only [height]) heightHi (by linarith only [yLo]) below left right
    (by linarith only [xBound]) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ nearHi apex disjoint
    rightMin fits (fun _ => checked.1) (fun _ => checked.2)
  all_goals norm_num [upperSourceCornerBox,Rat.cast_div]
  all_goals first | assumption | exact below.le | exact le_min_iff.mp nearLo

/-- At the original tilts, a trap with far height above 4.6 must extend
above 92 percent of that height on the left tilt and left of -0.45K on the far mirror. -/
theorem original_slopes_higher_trap_requires_left_corner_extent
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (height : (23/5:ℝ)<K)
    (yPos : 0<y) (below : y<1) (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (trapped : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    (23/25:ℝ)*K<max (ms 0).startPoint.2 (ms 0).endPoint.2 ∧
      min (ms 3).startPoint.1 (ms 3).endPoint.1<(-(9/20):ℝ)*K := by
  have base := highest_endpoint_covers_fit geo height yPos below left right disjoint trapped
  constructor
  · by_contra! cap
    apply trapped
    refine escape_with_wide_certificate geo height yPos below left right disjoint ?_ wideLeft_checked
    refine ⟨?_,base.rightCeiling,base.farFloor,base.farCeiling,
      base.rightLowerCover,base.rightUpperCover,base.leftUpperCover,base.farLowerCover,base.farUpperCover⟩
    intro a eq
    have same : ((23/25):ℚ)=a := Option.some.inj eq
    subst a
    simpa [Rat.cast_neg,Rat.cast_div] using cap
  · by_contra! cap
    apply trapped
    refine escape_with_wide_certificate geo height yPos below left right disjoint ?_ wideFarLeft_checked
    refine ⟨base.leftCeiling,base.rightCeiling,?_,base.farCeiling,
      base.rightLowerCover,base.rightUpperCover,base.leftUpperCover,base.farLowerCover,base.farUpperCover⟩
    intro a eq
    have same : ((-(9/20)):ℚ)=a := Option.some.inj eq
    subst a
    simpa [Rat.cast_neg,Rat.cast_div] using cap

/-- In the upper source band, a trap needs its tilted mirrors to reach above
96 and 98 percent of the far height, and its far mirror to extend left of -0.56K. -/
theorem original_slopes_upper_source_trap_requires_far_corner_extent
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (height : 5<K) (yLo : (989/1000:ℝ)≤y) (ratioLo : (33/20:ℝ)≤x/y)
    (yPos : 0<y) (below : y<1) (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (trapped : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    (24/25:ℝ)*K<max (ms 0).startPoint.2 (ms 0).endPoint.2 ∧
    (49/50:ℝ)*K<max (ms 1).startPoint.2 (ms 1).endPoint.2 ∧
      min (ms 3).startPoint.1 (ms 3).endPoint.1<(-(14/25):ℝ)*K := by
  have base := highest_endpoint_covers_fit geo (by linarith only [height]) yPos below left right disjoint trapped
  refine ⟨?_,?_,?_⟩
  · by_contra! cap
    apply trapped
    refine escape_with_upper_certificate geo height yLo ratioLo yPos below left right disjoint ?_ (fun h => by simpa using h) upperLeft_checked
    refine ⟨?_,base.rightCeiling,base.farFloor,base.farCeiling,
      base.rightLowerCover,base.rightUpperCover,base.leftUpperCover,base.farLowerCover,base.farUpperCover⟩
    intro a eq
    have same : ((24/25):ℚ)=a := Option.some.inj eq
    subst a
    simpa [Rat.cast_neg,Rat.cast_div] using cap
  · by_contra! cap
    apply trapped
    refine escape_with_upper_certificate geo height yLo ratioLo yPos below left right disjoint ?_ (fun h => by simpa using h) upperRight_checked
    refine ⟨base.leftCeiling,?_,base.farFloor,base.farCeiling,
      base.rightLowerCover,base.rightUpperCover,base.leftUpperCover,base.farLowerCover,base.farUpperCover⟩
    intro a eq
    have same : ((49/50):ℚ)=a := Option.some.inj eq
    subst a
    simpa [Rat.cast_neg,Rat.cast_div] using cap
  · by_contra! cap
    apply trapped
    refine escape_with_upper_certificate geo height yLo ratioLo yPos below left right disjoint ?_ (fun h => by simpa using h) upperFarLeft_checked
    refine ⟨base.leftCeiling,base.rightCeiling,?_,base.farCeiling,
      base.rightLowerCover,base.rightUpperCover,base.leftUpperCover,base.farLowerCover,base.farUpperCover⟩
    intro a eq
    have same : ((-(14/25)):ℚ)=a := Option.some.inj eq
    subst a
    simpa [Rat.cast_neg,Rat.cast_div] using cap

/-- At the upper source band, the gap at the left far corner is smaller
than 0.04K in the coordinate of the segment that misses the corner. -/
theorem original_slopes_upper_source_trap_requires_narrow_left_gap
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (height : 5<K) (yLo : (989/1000:ℝ)≤y) (ratioLo : (33/20:ℝ)≤x/y)
    (yPos : 0<y) (below : y<1) (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (trapped : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    (0 < K-max (ms 0).startPoint.2 (ms 0).endPoint.2 ∧
      K-max (ms 0).startPoint.2 (ms 0).endPoint.2 < (1/25:ℝ)*K) ∨
    (0 < min (ms 3).startPoint.1 (ms 3).endPoint.1-(-(3/5):ℝ)*K ∧
      min (ms 3).startPoint.1 (ms 3).endPoint.1-(-(3/5):ℝ)*K < (1/25:ℝ)*K) := by
  obtain ⟨leftTop,_,farLeft⟩ := original_slopes_upper_source_trap_requires_far_corner_extent
    geo height yLo ratioLo yPos below left right disjoint trapped
  rcases (original_slopes_trap_requires_far_corner_gaps geo yPos below left right disjoint trapped).1
    with tiltGap | flatGap
  · exact .inl ⟨sub_pos.mpr tiltGap, by linarith only [leftTop]⟩
  · exact .inr ⟨sub_pos.mpr flatGap, by linarith only [farLeft]⟩

private def upperEndpointCovers : EndpointConstraints :=
  { highestEndpointCovers with
    leftUpperCover := some (24/25)
    rightUpperCover := some (49/50)
    farLowerCover := some (-(14/25)) }

private def shortFarRight : EndpointConstraints :=
  { upperEndpointCovers with farCeiling := some (33/20) }

private def shortFarLeft : EndpointConstraints :=
  { upperEndpointCovers with farFloor := some (-(57/100)) }

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem short_far_right_checked : (upperSourceCornerBox shortFarRight 0 (-500) (-76)).BothCertified := by
  constructor
  · unfold ProbeBox.NearCertified
    decide +kernel
  · unfold ProbeBox.FarCertified
    decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem short_far_left_checked : (upperSourceCornerBox shortFarLeft 0 (-461) (-192)).BothCertified := by
  constructor
  · unfold ProbeBox.NearCertified
    decide +kernel
  · unfold ProbeBox.FarCertified
    decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem high_lower_right_tip_checked : (upperSourceCornerBox upperEndpointCovers (11/100) (-(48539/100)) (-120)).BothCertified := by
  constructor
  · unfold ProbeBox.NearCertified
    decide +kernel
  · unfold ProbeBox.FarCertified
    decide +kernel

private theorem upper_endpoint_covers_fit
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (height : 5<K) (yLo : (989/1000:ℝ)≤y) (ratioLo : (33/20:ℝ)≤x/y)
    (yPos : 0<y) (below : y<1) (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (trapped : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    upperEndpointCovers.Fits ms K := by
  have previous := highest_endpoint_covers_fit geo (by linarith only [height]) yPos below left right disjoint trapped
  obtain ⟨leftTop,rightTop,farLeft⟩ :=
  original_slopes_upper_source_trap_requires_far_corner_extent geo height yLo ratioLo yPos below left right disjoint trapped
  refine ⟨previous.leftCeiling,previous.rightCeiling,previous.farFloor,previous.farCeiling,
    previous.rightLowerCover,?_,?_,?_,previous.farUpperCover⟩
  · intro a eq
    have same : (49/50:ℚ)=a := Option.some.inj eq
    subst a
    simpa [Rat.cast_div] using rightTop.le
  · intro a eq
    have same : (24/25:ℚ)=a := Option.some.inj eq
    subst a
    simpa [Rat.cast_div] using leftTop.le
  · intro a eq
    have same : (-(14/25):ℚ)=a := Option.some.inj eq
    subst a
    simpa [Rat.cast_neg,Rat.cast_div] using farLeft.le

/-- In the upper source band, a trap's far mirror must reach past
-0.57K on the left and 1.65K on the right. The right tilt's lower tip is below 0.11. -/
theorem original_slopes_upper_source_trap_requires_wide_far_and_low_right
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (height : 5<K) (yLo : (989/1000:ℝ)≤y) (ratioLo : (33/20:ℝ)≤x/y)
    (yPos : 0<y) (below : y<1) (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (trapped : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    min (ms 3).startPoint.1 (ms 3).endPoint.1<(-(57/100):ℝ)*K ∧
    (33/20:ℝ)*K<max (ms 3).startPoint.1 (ms 3).endPoint.1 ∧
      min (ms 1).startPoint.2 (ms 1).endPoint.2<(11/100:ℝ) := by
  have base := upper_endpoint_covers_fit geo height yLo ratioLo yPos below left right disjoint trapped
  refine ⟨?_,?_,?_⟩
  · by_contra! cap
    apply trapped
    refine escape_with_upper_certificate geo height yLo ratioLo yPos below left right disjoint ?_
      (fun h => by simpa using h) short_far_left_checked
    refine ⟨base.leftCeiling,base.rightCeiling,?_,base.farCeiling,
      base.rightLowerCover,base.rightUpperCover,base.leftUpperCover,base.farLowerCover,base.farUpperCover⟩
    intro a eq
    have same : (-(57/100):ℚ)=a := Option.some.inj eq
    subst a
    simpa [Rat.cast_neg,Rat.cast_div] using cap
  · by_contra! cap
    apply trapped
    refine escape_with_upper_certificate geo height yLo ratioLo yPos below left right disjoint ?_
      (fun h => by simpa using h) short_far_right_checked
    refine ⟨base.leftCeiling,base.rightCeiling,base.farFloor,?_,
      base.rightLowerCover,base.rightUpperCover,base.leftUpperCover,base.farLowerCover,base.farUpperCover⟩
    intro a eq
    have same : (33/20:ℚ)=a := Option.some.inj eq
    subst a
    simpa [Rat.cast_div] using cap
  · by_contra! cap
    apply trapped
    exact escape_with_upper_certificate geo height yLo ratioLo yPos below left right disjoint base
      (fun _ => by simpa [Rat.cast_div] using cap) high_lower_right_tip_checked

/-- In the upper source band a trapping layout leaves a gap below 0.05K
at the right far corner, in the coordinate of the segment missing the corner. -/
theorem original_slopes_upper_source_trap_requires_narrow_right_gap
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (height : 5<K) (yLo : (989/1000:ℝ)≤y) (ratioLo : (33/20:ℝ)≤x/y)
    (yPos : 0<y) (below : y<1) (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (trapped : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    (0<K-max (ms 1).startPoint.2 (ms 1).endPoint.2 ∧
      K-max (ms 1).startPoint.2 (ms 1).endPoint.2<(1/20:ℝ)*K) ∨
    (0<(17/10:ℝ)*K-max (ms 3).startPoint.1 (ms 3).endPoint.1 ∧
      (17/10:ℝ)*K-max (ms 3).startPoint.1 (ms 3).endPoint.1<(1/20:ℝ)*K) := by
  have Kpos : 0<K := by linarith only [height]
  have rightTop := (original_slopes_upper_source_trap_requires_far_corner_extent
    geo height yLo ratioLo yPos below left right disjoint trapped).2.1
  have farRight := (original_slopes_upper_source_trap_requires_wide_far_and_low_right
    geo height yLo ratioLo yPos below left right disjoint trapped).2.1
  rcases (original_slopes_trap_requires_far_corner_gaps geo yPos below left right disjoint trapped).2
    with tiltGap | flatGap
  · exact .inl ⟨sub_pos.mpr tiltGap, by linarith only [rightTop,Kpos]⟩
  · exact .inr ⟨sub_pos.mpr flatGap, by linarith only [farRight]⟩

private def farRight167 : EndpointConstraints :=
  { upperEndpointCovers with
    rightLowerCover := some (11/100)
    farLowerCover := some (-(57/100))
    farUpperCover := some (33/20)
    farCeiling := some (167/100) }

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem far_right_167_checked :
    (upperSourceCornerBox farRight167 0 (-500) (-(382/5))).BothCertified := by
  constructor
  · unfold ProbeBox.NearCertified
    decide +kernel
  · unfold ProbeBox.FarCertified
    decide +kernel

/-- The far mirror reaches beyond 1.67K in the upper source band if every ray is trapped. -/
theorem original_slopes_upper_source_trap_requires_far_right_past_167
    {ms : Fin 4 → Mirror} {K x y : ℝ} (geo : Layout ms (-(3/5)) (17/10) 1 K)
    (height : 5<K) (yLo : (989/1000:ℝ)≤y) (ratioLo : (33/20:ℝ)≤x/y)
    (yPos : 0<y) (below : y<1) (left : (-(3/5))*y<x) (right : x<(17/10)*y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (trapped : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    (167/100:ℝ)*K<max (ms 3).startPoint.1 (ms 3).endPoint.1 := by
  have base := upper_endpoint_covers_fit geo height yLo ratioLo yPos below left right disjoint trapped
  obtain ⟨farLeft,farRight,lowerRight⟩ :=
    original_slopes_upper_source_trap_requires_wide_far_and_low_right geo height yLo ratioLo yPos below left right disjoint trapped
  by_contra! cap
  apply trapped
  refine escape_with_upper_certificate geo height yLo ratioLo yPos below left right disjoint ?_
    (fun h => by simpa using h) far_right_167_checked
  refine ⟨base.leftCeiling,base.rightCeiling,base.farFloor,?_,
    ?_,base.rightUpperCover,base.leftUpperCover,?_,?_⟩
  · intro a eq
    have same : (167/100:ℚ)=a := Option.some.inj eq
    subst a
    simpa [Rat.cast_div] using cap
  · intro a eq
    have same : (11/100:ℚ)=a := Option.some.inj eq
    subst a
    simpa [Rat.cast_div] using lowerRight.le
  · intro a eq
    have same : (-(57/100):ℚ)=a := Option.some.inj eq
    subst a
    simpa [Rat.cast_neg,Rat.cast_div] using farLeft.le
  · intro a eq
    have same : (33/20:ℚ)=a := Option.some.inj eq
    subst a
    simpa [Rat.cast_div] using farRight.le

#print axioms original_slopes_higher_trap_requires_left_corner_extent
#print axioms original_slopes_upper_source_trap_requires_far_corner_extent
#print axioms original_slopes_upper_source_trap_requires_narrow_left_gap
#print axioms original_slopes_upper_source_trap_requires_wide_far_and_low_right
#print axioms original_slopes_upper_source_trap_requires_narrow_right_gap
#print axioms original_slopes_upper_source_trap_requires_far_right_past_167

end OMA.S_mo_286155.ObtuseFarCornerBounds
