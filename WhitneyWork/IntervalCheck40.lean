import WhitneyLean
import WhitneyWork.IntervalClosed
import WhitneyWork.IntervalPlain487
import WhitneyWork.IntervalPlain488
namespace Whitney.Successive.Sums.Rounded
open Whitney.Maximum
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem seal6434 : Range 6434 6435 := Lower.Data.Span.one (finish (i := 6434) (test := block6434) (by decide +kernel))
theorem seal6435 : Range 6435 6436 := Lower.Data.Span.one (finish (i := 6435) (test := block6435) (by decide +kernel))
theorem seal6436 : Range 6436 6437 := Lower.Data.Span.one (finish (i := 6436) (test := block6436) (by decide +kernel))
theorem seal6437 : Range 6437 6438 := Lower.Data.Span.one (finish (i := 6437) (test := block6437) (by decide +kernel))
theorem seal6438 : Range 6438 6439 := Lower.Data.Span.one (finish (i := 6438) (test := block6438) (by decide +kernel))
theorem seal6439 : Range 6439 6440 := Lower.Data.Span.one (finish (i := 6439) (test := block6439) (by decide +kernel))
theorem seal6440 : Range 6440 6441 := Lower.Data.Span.one (finish (i := 6440) (test := block6440) (by decide +kernel))
theorem seal6441 : Range 6441 6442 := Lower.Data.Span.one (finish (i := 6441) (test := block6441) (by decide +kernel))
theorem seal6442 : Range 6442 6443 := Lower.Data.Span.one (finish (i := 6442) (test := block6442) (by decide +kernel))
theorem seal6443 : Range 6443 6444 := Lower.Data.Span.one (finish (i := 6443) (test := block6443) (by decide +kernel))
theorem seal6444 : Range 6444 6445 := Lower.Data.Span.one (finish (i := 6444) (test := block6444) (by decide +kernel))
theorem seal6445 : Range 6445 6446 := Lower.Data.Span.one (finish (i := 6445) (test := block6445) (by decide +kernel))
theorem seal6446 : Range 6446 6447 := Lower.Data.Span.one (finish (i := 6446) (test := block6446) (by decide +kernel))
theorem seal6447 : Range 6447 6448 := Lower.Data.Span.one (finish (i := 6447) (test := block6447) (by decide +kernel))
theorem seal6448 : Range 6448 6449 := Lower.Data.Span.one (finish (i := 6448) (test := block6448) (by decide +kernel))
theorem seal6449 : Range 6449 6450 := Lower.Data.Span.one (finish (i := 6449) (test := block6449) (by decide +kernel))
theorem seal6450 : Range 6450 6451 := Lower.Data.Span.one (finish (i := 6450) (test := block6450) (by decide +kernel))
theorem seal6451 : Range 6451 6452 := Lower.Data.Span.one (finish (i := 6451) (test := block6451) (by decide +kernel))
theorem seal6452 : Range 6452 6453 := Lower.Data.Span.one (finish (i := 6452) (test := block6452) (by decide +kernel))
theorem seal6453 : Range 6453 6454 := Lower.Data.Span.one (finish (i := 6453) (test := block6453) (by decide +kernel))
theorem proof6434 : Range 6434 6454 :=
  (Lower.Data.Span.join (Lower.Data.Span.join (Lower.Data.Span.join (Lower.Data.Span.join seal6434 seal6435) (Lower.Data.Span.join seal6436 (Lower.Data.Span.join seal6437 seal6438))) (Lower.Data.Span.join (Lower.Data.Span.join seal6439 seal6440) (Lower.Data.Span.join seal6441 (Lower.Data.Span.join seal6442 seal6443)))) (Lower.Data.Span.join (Lower.Data.Span.join (Lower.Data.Span.join seal6444 seal6445) (Lower.Data.Span.join seal6446 (Lower.Data.Span.join seal6447 seal6448))) (Lower.Data.Span.join (Lower.Data.Span.join seal6449 seal6450) (Lower.Data.Span.join seal6451 (Lower.Data.Span.join seal6452 seal6453)))))
end Whitney.Successive.Sums.Rounded
