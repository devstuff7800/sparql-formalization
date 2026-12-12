import { defineConfig } from "vite";

export default defineConfig({
  // Relative asset paths, so the build can be served from any directory.
  base: "./",
  build: { target: "es2022" },
});
