// RUN: not veir-opt %s 2>&1 | filecheck %s
// RUN: %if mlir-min-23 %{ MLIR_INVALID %}

// The outer dimensions of the packed type of `linalg.pack` are the dimensions of the source, divided by their tile and rounded up, and permuted. Extra padding is not allowed.
"builtin.module"() ({
  "func.func"() <{function_type = (tensor<5x6xi32>, tensor<4x6x2xi32>, i32, i64, index) -> (), sym_name = "main"}> ({
  ^bb0(%u: tensor<5x6xi32>, %p: tensor<4x6x2xi32>, %c: i32, %f: i64, %i: index):
    %0 = "linalg.pack"(%u, %p, %c) <{inner_dims_pos = array<i64: 0>, operandSegmentSizes = array<i32: 1, 1, 1, 0>, static_inner_tiles = array<i64: 2>}> : (tensor<5x6xi32>, tensor<4x6x2xi32>, i32) -> tensor<4x6x2xi32>
    "func.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: linalg.pack: expected #[3, 6, 2] for the packed domain value, got #[4, 6, 2]
