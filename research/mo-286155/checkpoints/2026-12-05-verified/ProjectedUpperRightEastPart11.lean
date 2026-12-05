import ProjectedUpperRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover upperRightEastBox 1 (52929/4096) (106325/8192) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover upperRightEastBox 1 (106325/8192) (106775/8192) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover upperRightEastBox 1 (106775/8192) (107209/8192) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover upperRightEastBox 1 (107209/8192) (107627/8192) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover upperRightEastBox 1 (107627/8192) (54015/4096) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf5 : ProjectionCover upperRightEastBox 1 (54015/4096) (54209/4096) :=
  ProjectionCover.strip (pairs := 10) (nearFirst := true) (by decide +kernel)

private theorem leaf6 : ProjectionCover upperRightEastBox 1 (54209/4096) (425/32) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : ProjectionCover upperRightEastBox 1 (425/32) (6823/512) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : ProjectionCover upperRightEastBox 1 (6823/512) (109523/8192) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := false) (by decide +kernel)

private theorem leaf9 : ProjectionCover upperRightEastBox 1 (109523/8192) (109865/8192) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := false) (by decide +kernel)

private theorem leaf10 : ProjectionCover upperRightEastBox 1 (109865/8192) (110195/8192) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := false) (by decide +kernel)

private theorem leaf11 : ProjectionCover upperRightEastBox 1 (110195/8192) (110513/8192) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := false) (by decide +kernel)

private theorem leaf12 : ProjectionCover upperRightEastBox 1 (110513/8192) (110819/8192) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := false) (by decide +kernel)

private theorem leaf13 : ProjectionCover upperRightEastBox 1 (110819/8192) (55557/4096) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := false) (by decide +kernel)

private theorem leaf14 : ProjectionCover upperRightEastBox 1 (55557/4096) (13925/1024) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf15 : ProjectionCover upperRightEastBox 1 (13925/1024) (111715/8192) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf16 : ProjectionCover upperRightEastBox 1 (111715/8192) (112063/8192) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf17 : ProjectionCover upperRightEastBox 1 (112063/8192) (112447/8192) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf18 : ProjectionCover upperRightEastBox 1 (112447/8192) (112871/8192) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

private theorem leaf19 : ProjectionCover upperRightEastBox 1 (112871/8192) (28335/2048) :=
  ProjectionCover.strip (pairs := 11) (nearFirst := true) (by decide +kernel)

theorem projectedUpperRightEastPart11 : ProjectionCover upperRightEastBox 1 (52929/4096) (28335/2048) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
