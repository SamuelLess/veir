// RUN: not veir-opt %s 2>&1 | filecheck %s
// RUN: %if mlir-min-23 %{ MLIR_INVALID %}

// The outer permutation of `linalg.unpack` is a permutation.
"builtin.module"() ({
  "func.func"() <{function_type = (tensor<4x6xi32>, tensor<2x6x2xi32>, i32, i64, index) -> (), sym_name = "main"}> ({
  ^bb0(%u: tensor<4x6xi32>, %p: tensor<2x6x2xi32>, %c: i32, %f: i64, %i: index):
    %0 = "linalg.unpack"(%p, %u) <{inner_dims_pos = array<i64: 0>, outer_dims_perm = array<i64: 1, 1>, static_inner_tiles = array<i64: 2>}> : (tensor<2x6x2xi32>, tensor<4x6xi32>) -> tensor<4x6xi32>
    "func.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: linalg.unpack: invalid outer_dims_perm vector
