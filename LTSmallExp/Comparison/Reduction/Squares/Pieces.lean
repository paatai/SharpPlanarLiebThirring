import LTSmallExp.Comparison.Reduction.Squares.Final
import LTSmallExp.Comparison.Reduction.Squares.Geometry
import LTSmallExp.Comparison.Reduction.Squares.Transport

/-!
# Completing the squares from the regularity of the pieces

`realform_squares_of_pieces`: `RealformSquaresStatement` holds once the pieces of the bands are
regular and the fast cores have positive mass (`Config.bandSites_pieces`), by
`realform_squares_of_facts` with the band facts `Config.squaresGeom`, `Config.varianceB`,
`Config.tailsB` and `Config.veryB`.
-/

namespace LTSmallExp.Comparison

theorem realform_squares_of_pieces (hpieces : Config.BandPiecesStatement) :
    RealformSquaresStatement :=
  realform_squares_of_facts hpieces Config.squaresGeom Config.varianceB Config.tailsB
    Config.veryB

end LTSmallExp.Comparison
