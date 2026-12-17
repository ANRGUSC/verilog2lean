library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
entity accumulator is
  port (clk, rst, en : in std_logic;
        a, b : in unsigned(7 downto 0);
        y : out unsigned(7 downto 0));
end entity;
architecture rtl of accumulator is
begin
  process(clk)
  begin
    if rising_edge(clk) then
      if rst = '1' then
        y <= (others => '0');
      elsif en = '1' then
        y <= (y + (a xor b));
      end if;
    end if;
  end process;
end architecture;
