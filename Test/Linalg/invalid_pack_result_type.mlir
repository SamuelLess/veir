// RUN: not veir-opt %s 2>&1 | filecheck %s
// RUN: %if mlir-min-23 %{ MLIR_INVALID %}

// The result of `linalg.pack` has the type of its destination.
"builtin.module"() ({
  "func.func"() <{function_type = (tensor<4x6xi32>, tensor<2x6x2xi32>, i32, i64, index) -> (), sym_name = "main"}> ({
  ^bb0(%u: tensor<4x6xi32>, %p: tensor<2x6x2xi32>, %c: i32, %f: i64, %i: index):
    %0 = "linalg.pack"(%u, %p) <{inner_dims_pos = array<i64: 0>, operandSegmentSizes = array<i32: 1, 1, 0, 0>, static_inner_tiles = array<i64: 2>}> : (tensor<4x6xi32>, tensor<2x6x2xi32>) -> tensor<12x2xi32>
    "func.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: linalg.pack: Expected the result to have the type of the destination
