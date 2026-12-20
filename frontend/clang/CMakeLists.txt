cmake_minimum_required(VERSION 3.20)
project(fracture-clang LANGUAGES C CXX)

find_package(Clang REQUIRED CONFIG)
if(LLVM_VERSION_MAJOR LESS 18)
  message(FATAL_ERROR "fracture-clang needs LLVM 18 or newer, found ${LLVM_VERSION}")
endif()

if(NOT CMAKE_BUILD_TYPE)
  set(CMAKE_BUILD_TYPE Release)
endif()
# -O1 keeps compile memory low; almost all the time is spent inside Clang anyway.
set(CMAKE_CXX_FLAGS_RELEASE "-O1")
set(CMAKE_CXX_STANDARD 17)
set(CMAKE_CXX_STANDARD_REQUIRED ON)
set(CMAKE_CXX_EXTENSIONS OFF)

add_executable(fracture-clang
  fir.cpp simplify.cpp context.cpp lower.cpp unit.cpp toolchain.cpp reuse.cpp main.cpp)

target_include_directories(fracture-clang SYSTEM PRIVATE ${LLVM_INCLUDE_DIRS} ${CLANG_INCLUDE_DIRS})
separate_arguments(LLVM_DEFS NATIVE_COMMAND "${LLVM_DEFINITIONS}")
target_compile_definitions(fracture-clang PRIVATE ${LLVM_DEFS})
target_compile_options(fracture-clang PRIVATE -Wall -Wextra -fno-exceptions)
if(NOT LLVM_ENABLE_RTTI)
  target_compile_options(fracture-clang PRIVATE -fno-rtti)
endif()

# Fallback for finding Clang's builtin headers when the binary is run elsewhere.
find_program(CLANG_EXE clang HINTS ${LLVM_TOOLS_BINARY_DIR} NO_DEFAULT_PATH)
if(CLANG_EXE)
  execute_process(COMMAND ${CLANG_EXE} -print-resource-dir
    OUTPUT_VARIABLE RESOURCE_DIR OUTPUT_STRIP_TRAILING_WHITESPACE)
endif()
if(NOT RESOURCE_DIR)
  set(RESOURCE_DIR "${LLVM_LIBRARY_DIR}/clang/${LLVM_VERSION_MAJOR}")
endif()
set_source_files_properties(toolchain.cpp PROPERTIES
  COMPILE_DEFINITIONS "FRACTURE_RESOURCE_DIR=\"${RESOURCE_DIR}\"")

# Shared libraries when available: much less memory to link.
if(TARGET clang-cpp)
  target_link_libraries(fracture-clang PRIVATE clang-cpp)
else()
  target_link_libraries(fracture-clang PRIVATE clangTooling clangFrontend clangAnalysis clangAST clangLex clangBasic)
endif()
if(TARGET LLVM)
  target_link_libraries(fracture-clang PRIVATE LLVM)
else()
  llvm_map_components_to_libnames(LLVM_LIBS support option)
  target_link_libraries(fracture-clang PRIVATE ${LLVM_LIBS})
endif()
