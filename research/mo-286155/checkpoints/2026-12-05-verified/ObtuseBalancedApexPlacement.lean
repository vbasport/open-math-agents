import ObtuseBalancedTiltsScaled

namespace OMA.S_mo_286155.ObtuseHalfTurnEscape

open AdaptiveApex TrapezoidBase MirrorInteriorLeg MirrorTipConventions

/-- A source close to the intersection supplies the projection
bound for any upper level. The two constants set the angular and
radial bounds of that source region. -/
theorem escape_of_low_source_projection {ms : Fin 4 → Mirror} {k q K x y radius slope : ℝ}
    (geo : Layout ms (-k) q 1 K) (kPos : 0<k) (qPos : 0<q) (yPos : 0<y)
    (slopeLo : 0≤slope) (slopeHi : slope<1) (radiusHi : radius<k)
    (room : slope*radius≤(1+slope)/16)
    (central : |x|≤slope*(min k q)*y) (low : |x|+(max k q)*y≤radius)
    (certify : x∈Set.Icc (-(1/16):ℝ) (57/10) → y<1 → x≤slope*k*y →
      (-k)*y<x → x<q*y → x+(1-y)*((-k)*K-x)/(K-y)<radius-k →
      ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have centerLeft : |x|≤slope*k*y :=
    central.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (min_le_left k q) slopeLo) yPos.le)
  have centerRight : |x|≤slope*q*y :=
    central.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (min_le_right k q) slopeLo) yPos.le)
  have xY : |x|+k*y≤radius :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (le_max_left k q) yPos.le) |x|).trans low
  have absBound : |x|≤1/16 := by
    apply le_of_mul_le_mul_left _ (show 0<1+slope by linarith only [slopeLo])
    have weighted := mul_le_mul_of_nonneg_left xY slopeLo
    nlinarith only [centerLeft,weighted,room]
  have xBounds : x∈Set.Icc (-(1/16):ℝ) (57/10) :=
    ⟨by linarith only [absBound,neg_le_abs x],by linarith only [absBound,le_abs_self x]⟩
  have west : (-k)*y<x := by
    nlinarith only [centerLeft,neg_le_abs x,mul_pos (sub_pos.mpr slopeHi) (mul_pos kPos yPos)]
  have east : x<q*y := by
    nlinarith only [centerRight,le_abs_self x,mul_pos (sub_pos.mpr slopeHi) (mul_pos qPos yPos)]
  have under : y<1 := by
    apply lt_of_mul_lt_mul_left _ kPos.le
    rw [mul_one]
    linarith only [xY,abs_nonneg x,radiusHi]
  have denom := sub_pos.mpr (under.trans geo.heights)
  have ratioGap : (K-1)/(K-y)<1 := (div_lt_one denom).mpr (by linarith only [under])
  have sourcePos : 0<x+k*y := by linarith only [west]
  have budget : x+k*y≤radius := by linarith only [xY,le_abs_self x]
  have strict := (mul_lt_mul_of_pos_left ratioGap sourcePos).trans_le
    (show (x+k*y)*1≤radius by simpa only [mul_one] using budget)
  have projection : x+(1-y)*((-k)*K-x)/(K-y)<radius-k := by
    have formula : x+(1-y)*((-k)*K-x)/(K-y)= -k+(x+k*y)*((K-1)/(K-y)) := by
      field_simp [denom.ne']
      ring
    rw [formula]
    linarith only [strict]
  exact certify xBounds under ((le_abs_self x).trans centerLeft) west east projection

private theorem escape_when_right_apex_is_missing {ms : Fin 4 → Mirror} {k q K x y : ℝ}
    (geo : Layout ms (-k) q 1 K) (kLarge : 100≤k) (qLarge : 100≤q) (ratio : q≤(107/100)*k)
    (yPos : 0<y) (central : |x|≤(13/25)*(min k q)*y)
    (low : |x|+(max k q)*y≤1/8) (missing : (0,0)∉(ms 1).reflectingSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  apply escape_of_low_source_projection geo (by linarith only [kLarge])
    (by linarith only [qLarge]) yPos (by norm_num) (by norm_num)
    (by linarith only [kLarge]) (by norm_num) central low
  intro xBounds under center west east projection
  exact escape_of_balanced_tilt_projection_in_wedge geo kLarge (by linarith only [qLarge]) ratio
    xBounds yPos under center west east (.inl missing) projection disjoint

/-- Choosing the tilted mirror that may contain the apex transports
a one-sided escape certificate to every apex placement. -/
theorem escape_by_choosing_apex_orientation {ms : Fin 4 → Mirror} {k q K x y : ℝ}
    (geo : Layout ms (-k) q 1 K)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (originalCase : (0,0)∉(ms 1).reflectingSegment →
      ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩)
    (reflectedCase :
      let scene (i : Fin 4) := ObtuseCornerReduction.flip.mirror (ms (ObtuseApexAllSpans.swap i))
      Layout scene (-q) k 1 K → (0,0)∉(scene 1).reflectingSegment →
      (∀ i j, i≠j → Disjoint (scene i).closedSegment (scene j).closedSegment) →
      ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips scene ⟨(-x,y),v⟩) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  by_cases right : (0,0)∈(ms 1).reflectingSegment
  · let flip := ObtuseCornerReduction.flip
    let swap := ObtuseApexAllSpans.swap
    have left : (0,0)∉(ms 0).reflectingSegment := by
      intro hit
      exact Set.disjoint_left.mp (disjoint 0 1 (by decide))
        (MirrorSeparation.reflecting_closed hit) (MirrorSeparation.reflecting_closed right)
    have mapped : Layout (fun i => flip.mirror (ms (swap i))) (-q) k 1 K := by
      simpa [flip,swap] using ReflectingCornerEscapeFan.flipped_layout geo
    have missing : (0,0)∉(flip.mirror (ms (swap 1))).reflectingSegment := by
      intro hit
      rw [show swap 1=0 by decide] at hit
      apply left
      apply (MirrorFrame.map_reflectingSegment flip (0,0) (ms 0)).mp
      simpa [flip,ObtuseCornerReduction.flip_point] using hit
    obtain ⟨w,moving,escapes⟩ := reflectedCase mapped missing
      (ReflectingCornerEscapeFan.flipped_disjoint disjoint)
    obtain ⟨v,same⟩ := MirrorFrame.vector_surj flip w
    refine ⟨v,(MirrorFrame.vector_ne_zero_iff flip v).mp (by rwa [same]),?_⟩
    apply ObtuseApexAllSpans.reindex_escape
    apply (MirrorTipFrame.map_tip_escape_iff flip (fun i => ms (swap i)) _).mp
    have shape : flip.ray ⟨(x,y),v⟩=(⟨(-x,y),w⟩ : Ray) := by
      change (⟨flip.point (x,y),flip.vector v⟩ : Ray)=_
      rw [same,show flip.point (x,y)=(-x,y) from ObtuseCornerReduction.flip_point _]
    rw [shape]
    exact escapes
  · exact originalCase right

/-- Choose the orientation according to which tilted segment can
contain the apex in its relative interior. This removes the placement
condition for comparable tilt magnitudes and low sources. -/
theorem escape_for_comparable_tilts_at_any_upper_height {ms : Fin 4 → Mirror} {k q K x y : ℝ}
    (geo : Layout ms (-k) q 1 K) (kLarge : 100≤k) (qLarge : 100≤q)
    (leftRatio : k≤(107/100)*q) (rightRatio : q≤(107/100)*k)
    (yPos : 0<y) (central : |x|≤(13/25)*(min k q)*y) (low : |x|+(max k q)*y≤1/8)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  apply escape_by_choosing_apex_orientation geo disjoint
  · exact fun missing => escape_when_right_apex_is_missing geo kLarge qLarge rightRatio
      yPos central low missing disjoint
  · intro scene mapped missing apart
    exact escape_when_right_apex_is_missing mapped (x := -x) qLarge kLarge leftRatio yPos
      (by simpa only [abs_neg,min_comm q k] using central)
      (by simpa only [abs_neg,max_comm q k] using low) missing apart

/-- The same placement-independent escape result at an arbitrary
positive lower-mirror height. -/
theorem escape_for_comparable_tilts_at_any_upper_height_scaled {ms : Fin 4 → Mirror}
    {k q H K x y : ℝ} (geo : Layout ms (-k) q H K) (hPos : 0<H)
    (kLarge : 100≤k) (qLarge : 100≤q) (leftRatio : k≤(107/100)*q) (rightRatio : q≤(107/100)*k)
    (yPos : 0<y) (central : |x|≤(13/25)*(min k q)*y) (low : |x|+(max k q)*y≤H/8)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  apply escape_of_normalized_layout geo hPos
  intro scene mapped
  have center : |x/H|≤(13/25)*(min k q)*(y/H) := by
    rw [abs_div,abs_of_pos hPos,←mul_div_assoc]
    exact div_le_div_of_nonneg_right central hPos.le
  have source : |x/H|+(max k q)*(y/H)≤1/8 := by
    rw [abs_div,abs_of_pos hPos,←mul_div_assoc,←add_div]
    exact (div_le_iff₀ hPos).mpr (by linarith only [low])
  exact escape_for_comparable_tilts_at_any_upper_height mapped kLarge qLarge leftRatio rightRatio
    (div_pos yPos hPos) center source
    (fun i j distinct => (MirrorFrame.map_disjoint (normalizationFrame H hPos) _ _).mpr (disjoint i j distinct))

#print axioms escape_of_low_source_projection
#print axioms escape_by_choosing_apex_orientation
#print axioms escape_for_comparable_tilts_at_any_upper_height
#print axioms escape_for_comparable_tilts_at_any_upper_height_scaled

end OMA.S_mo_286155.ObtuseHalfTurnEscape
