// RUN: veir-opt %s -p=linalg-puddle | filecheck %s
// RUN: veir-opt %s -p=linalg-puddle --print-op-generic | veir-opt > /dev/null
// An input of a `linalg.generic` that its body does not use is removed, with its
// indexing map and its block argument (upstream MLIR's
// `DeduplicateAndRemoveDeadOperandsAndResults`), if the remaining operands infer
// the same loop bounds, and the body only yields block arguments. The rewritten
// generic is kept without uses, as the rewriter cannot erase operations with
// regions (`Pattern.compileKeepOp`).
"builtin.module"() ({
// The dead input can be the first one, and a scalar.
// CHECK-LABEL: func.func @dead_first
// CHECK-SAME:    (%[[A:[^:]+]]: i32, %[[B:[^:]+]]: tensor<4x8xi32>, %[[C:[^:]+]]: tensor<8x4xi32>)
// CHECK:         %[[R:.*]] = "linalg.generic"(%[[B]], %[[C]]) <{"indexing_maps" = [affine_map<(d0, d1) -> (d0, d1)>, affine_map<(d0, d1) -> (d1, d0)>], "iterator_types" = [#linalg.iterator_type<parallel>, #linalg.iterator_type<parallel>], "operandSegmentSizes" = array<i32: 1, 1>}> ({
// CHECK-NEXT:    ^{{.*}}(%[[X:[^ :]+]] : i32, %[[Z:[^ :]+]] : i32):
// CHECK-NEXT:      "linalg.yield"(%[[X]]) : (i32) -> ()
// CHECK-NEXT:    }) : (tensor<4x8xi32>, tensor<8x4xi32>) -> tensor<8x4xi32>
// CHECK:         "func.return"(%[[R]])
"func.func"() <{function_type = (i32, tensor<4x8xi32>, tensor<8x4xi32>) -> tensor<8x4xi32>, sym_name = "dead_first"}> ({
^bb0(%a: i32, %b: tensor<4x8xi32>, %c: tensor<8x4xi32>):
  %0 = "linalg.generic"(%a, %b, %c) <{indexing_maps = [affine_map<(d0, d1) -> ()>, affine_map<(d0, d1) -> (d0, d1)>, affine_map<(d0, d1) -> (d1, d0)>], iterator_types = [#linalg.iterator_type<parallel>, #linalg.iterator_type<parallel>], operandSegmentSizes = array<i32: 2, 1>}> ({
  ^bb0(%x: i32, %y: i32, %z: i32):
    "linalg.yield"(%y) : (i32) -> ()
  }) : (i32, tensor<4x8xi32>, tensor<8x4xi32>) -> tensor<8x4xi32>
  "func.return"(%0) : (tensor<8x4xi32>) -> ()
}) : () -> ()
// The dead input can be the second one.
// CHECK-LABEL: func.func @dead_second
// CHECK-SAME:    (%[[A:[^:]+]]: tensor<4x8xi32>, %[[B:[^:]+]]: i32, %[[C:[^:]+]]: tensor<8x4xi32>)
// CHECK:         %[[R:.*]] = "linalg.generic"(%[[A]], %[[C]]) <{"indexing_maps" = [affine_map<(d0, d1) -> (d0, d1)>, affine_map<(d0, d1) -> (d1, d0)>], "iterator_types" = [#linalg.iterator_type<parallel>, #linalg.iterator_type<parallel>], "operandSegmentSizes" = array<i32: 1, 1>}> ({
// CHECK-NEXT:    ^{{.*}}(%[[X:[^ :]+]] : i32, %[[Z:[^ :]+]] : i32):
// CHECK-NEXT:      "linalg.yield"(%[[X]]) : (i32) -> ()
// CHECK-NEXT:    }) : (tensor<4x8xi32>, tensor<8x4xi32>) -> tensor<8x4xi32>
// CHECK:         "func.return"(%[[R]])
"func.func"() <{function_type = (tensor<4x8xi32>, i32, tensor<8x4xi32>) -> tensor<8x4xi32>, sym_name = "dead_second"}> ({
^bb0(%a: tensor<4x8xi32>, %b: i32, %c: tensor<8x4xi32>):
  %0 = "linalg.generic"(%a, %b, %c) <{indexing_maps = [affine_map<(d0, d1) -> (d0, d1)>, affine_map<(d0, d1) -> ()>, affine_map<(d0, d1) -> (d1, d0)>], iterator_types = [#linalg.iterator_type<parallel>, #linalg.iterator_type<parallel>], operandSegmentSizes = array<i32: 2, 1>}> ({
  ^bb0(%x: i32, %y: i32, %z: i32):
    "linalg.yield"(%x) : (i32) -> ()
  }) : (tensor<4x8xi32>, i32, tensor<8x4xi32>) -> tensor<8x4xi32>
  "func.return"(%0) : (tensor<8x4xi32>) -> ()
}) : () -> ()
// A dead input of a body with operations is kept: Puddle only summarizes bodies
// that yield their block arguments.
// CHECK-LABEL: func.func @body_with_operations
// CHECK:         "linalg.generic"(%{{.*}}, %{{.*}}, %{{.*}})
// CHECK-NOT:     "linalg.generic"
// CHECK:         "func.return"
"func.func"() <{function_type = (tensor<4xi32>, tensor<4xi32>, tensor<4xi32>) -> tensor<4xi32>, sym_name = "body_with_operations"}> ({
^bb0(%a: tensor<4xi32>, %b: tensor<4xi32>, %c: tensor<4xi32>):
  %0 = "linalg.generic"(%a, %b, %c) <{indexing_maps = [affine_map<(d0) -> (d0)>, affine_map<(d0) -> (d0)>, affine_map<(d0) -> (d0)>], iterator_types = [#linalg.iterator_type<parallel>], operandSegmentSizes = array<i32: 2, 1>}> ({
  ^bb0(%x: i32, %y: i32, %z: i32):
    %s = "arith.addi"(%y, %z) : (i32, i32) -> i32
    "linalg.yield"(%s) : (i32) -> ()
  }) : (tensor<4xi32>, tensor<4xi32>, tensor<4xi32>) -> tensor<4xi32>
  "func.return"(%0) : (tensor<4xi32>) -> ()
}) : () -> ()
// A dead input is kept if it is the only operand that defines a loop bound, as
// in upstream.
// CHECK-LABEL: func.func @dead_defines_loop
// CHECK:         "linalg.generic"(%{{.*}}, %{{.*}}, %{{.*}})
// CHECK-NOT:     "linalg.generic"
// CHECK:         "func.return"
"func.func"() <{function_type = (tensor<4x8xi32>, tensor<4xi32>, tensor<4xi32>) -> tensor<4xi32>, sym_name = "dead_defines_loop"}> ({
^bb0(%a: tensor<4x8xi32>, %b: tensor<4xi32>, %c: tensor<4xi32>):
  %0 = "linalg.generic"(%a, %b, %c) <{indexing_maps = [affine_map<(d0, d1) -> (d0, d1)>, affine_map<(d0, d1) -> (d0)>, affine_map<(d0, d1) -> (d0)>], iterator_types = [#linalg.iterator_type<parallel>, #linalg.iterator_type<reduction>], operandSegmentSizes = array<i32: 2, 1>}> ({
  ^bb0(%x: i32, %y: i32, %z: i32):
    "linalg.yield"(%y) : (i32) -> ()
  }) : (tensor<4x8xi32>, tensor<4xi32>, tensor<4xi32>) -> tensor<4xi32>
  "func.return"(%0) : (tensor<4xi32>) -> ()
}) : () -> ()
}) : () -> ()
